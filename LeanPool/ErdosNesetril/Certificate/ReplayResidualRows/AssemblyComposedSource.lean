/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedWindow
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedAtoms
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier

private theorem windowEntriesPage (pageIndex count : ℕ) (page : Array ReplayTerms)
    (selected : AssemblyComposedAtoms.pages[pageIndex]? = some page)
    (size : page.size = count) (limit : count ≤ 32) :
    AssemblyComposedWindow.windowEntries AssemblyComposedAtoms.atom
      (pageIndex * 32) count = page.toList := by
  subst count
  apply List.ext_getElem
  · simp only [AssemblyComposedWindow.windowEntries, List.length_ofFn, Array.length_toList]
  · intro i _ hRight
    have index : i < page.size := by simpa only [Array.length_toList] using hRight
    have quotient : (pageIndex * 32 + i) / 32 = pageIndex := by omega
    have remainder : (pageIndex * 32 + i) % 32 = i := by omega
    simp only [AssemblyComposedWindow.windowEntries, List.getElem_ofFn,
      AssemblyComposedAtoms.atom, quotient, remainder, selected, Option.getD_some,
      Array.getElem?_eq_getElem index, Array.getElem_toList]


theorem windowEntries_append (a : ℕ → ReplayTerms) (start left right : ℕ) :
    AssemblyComposedWindow.windowEntries a start (left + right) =
      AssemblyComposedWindow.windowEntries a start left ++
        AssemblyComposedWindow.windowEntries a (start + left) right := by
  unfold AssemblyComposedWindow.windowEntries
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

theorem windowEntriesPageSlice (pageIndex offset count : ℕ) (page : Array ReplayTerms)
    (selected : AssemblyComposedAtoms.pages[pageIndex]? = some page)
    (size : offset + count ≤ page.size) (limit : offset + count ≤ 32) :
    AssemblyComposedWindow.windowEntries AssemblyComposedAtoms.atom
      (pageIndex * 32 + offset) count = (page.toList.drop offset).take count := by
  apply List.ext_getElem
  · simp only [AssemblyComposedWindow.windowEntries, List.length_ofFn, List.length_take,
      List.length_drop, Array.length_toList]
    omega
  · intro i leftIndex _
    have iCount : i < count := by
      simpa only [AssemblyComposedWindow.windowEntries, List.length_ofFn] using leftIndex
    have index : offset + i < page.size := by omega
    have quotient : (pageIndex * 32 + offset + i) / 32 = pageIndex := by omega
    have remainder : (pageIndex * 32 + offset + i) % 32 = offset + i := by omega
    simp only [AssemblyComposedWindow.windowEntries, List.getElem_ofFn,
      AssemblyComposedAtoms.atom, quotient, remainder, selected, Option.getD_some,
      Array.getElem?_eq_getElem index, List.getElem_take, List.getElem_drop, Array.getElem_toList]

theorem eqMerge04Part0000 : EN.Certificate.ReplayResidualRows.Merge04Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 32 = [
      EN.Certificate.ReplayResidualRows.LossSource.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource00240.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource00480.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0000.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0000.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0000.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0000.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0000.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0001.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0001.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0002.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0003.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0001.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0002.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0004.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0005.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0003.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0006.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0007.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0001.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0002.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0004.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0008.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0009.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0005.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0010.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0011.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0003.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0006.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0012.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0013.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0007.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0014.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0015.source]

theorem eqMerge04Part0001 : EN.Certificate.ReplayResidualRows.Merge04Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 32 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 32 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource00496.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource00752.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource00992.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0001.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0002.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0004.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0008.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0016.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0017.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0009.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0018.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0019.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0005.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0010.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0020.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0021.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0011.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0022.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0023.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0003.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0006.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0012.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0024.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0025.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0013.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0026.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0027.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0007.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0014.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0028.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0029.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0015.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0030.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0031.source]

theorem eqMerge04Part0002 : EN.Certificate.ReplayResidualRows.Merge04Part0002.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 64 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 64 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01008.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource01264.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource01504.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0002.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0004.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0008.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0016.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0032.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0033.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0017.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0034.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0035.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0009.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0018.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0036.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0037.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0019.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0038.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0039.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0005.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0010.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0020.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0040.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0041.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0021.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0042.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0043.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0011.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0022.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0044.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0045.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0023.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0046.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0047.source]

theorem eqMerge04Part0003 : EN.Certificate.ReplayResidualRows.Merge04Part0003.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 96 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 96 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01520.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource01776.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource02016.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0003.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0006.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0012.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0024.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0048.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0049.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0025.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0050.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0051.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0013.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0026.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0052.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0053.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0027.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0054.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0055.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0007.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0014.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0028.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0056.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0057.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0029.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0058.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0059.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0015.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0030.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0060.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0061.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0031.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0062.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0063.source]

theorem eqMerge04Part0004 : EN.Certificate.ReplayResidualRows.Merge04Part0004.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02032.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource02288.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource02528.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0004.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0008.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0016.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0032.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0064.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0065.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0033.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0066.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0067.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0017.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0034.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0068.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0069.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0035.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0070.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0071.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0009.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0018.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0036.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0072.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0073.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0037.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0074.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0075.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0019.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0038.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0076.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0077.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0039.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0078.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0079.source]

theorem eqMerge04Part0005 : EN.Certificate.ReplayResidualRows.Merge04Part0005.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 160 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 160 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02544.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource02800.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource03040.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0005.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0010.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0020.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0040.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0080.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0081.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0041.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0082.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0083.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0021.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0042.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0084.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0085.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0043.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0086.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0087.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0011.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0022.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0044.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0088.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0089.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0045.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0090.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0091.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0023.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0046.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0092.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0093.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0047.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0094.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0095.source]

theorem eqMerge04Part0006 : EN.Certificate.ReplayResidualRows.Merge04Part0006.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 192 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 192 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03056.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource03312.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource03552.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0006.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0012.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0024.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0048.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0096.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0097.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0049.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0098.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0099.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0025.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0050.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0100.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0101.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0051.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0102.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0103.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0013.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0026.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0052.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0104.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0105.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0053.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0106.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0107.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0027.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0054.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0108.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0109.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0055.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0110.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0111.source]

theorem eqMerge04Part0007 : EN.Certificate.ReplayResidualRows.Merge04Part0007.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 224 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 224 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03568.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource03824.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource04064.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0007.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0014.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0028.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0056.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0112.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0113.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0057.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0114.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0115.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0029.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0058.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0116.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0117.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0059.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0118.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0119.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0015.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0030.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0060.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0120.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0121.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0061.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0122.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0123.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0031.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0062.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0124.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0125.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0063.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0126.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0127.source]

theorem eqMerge04Part0008 : EN.Certificate.ReplayResidualRows.Merge04Part0008.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04080.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource04336.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource04576.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0008.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0016.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0032.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0064.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0128.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0129.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0065.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0130.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0131.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0033.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0066.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0132.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0133.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0067.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0134.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0135.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0017.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0034.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0068.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0136.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0137.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0069.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0138.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0139.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0035.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0070.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0140.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0141.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0071.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0142.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0143.source]

theorem eqMerge04Part0009 : EN.Certificate.ReplayResidualRows.Merge04Part0009.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 288 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 288 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04592.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource04848.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource05088.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0009.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0018.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0036.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0072.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0144.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0145.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0073.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0146.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0147.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0037.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0074.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0148.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0149.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0075.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0150.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0151.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0019.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0038.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0076.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0152.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0153.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0077.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0154.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0155.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0039.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0078.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0156.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0157.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0079.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0158.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0159.source]

theorem eqMerge04Part0010 : EN.Certificate.ReplayResidualRows.Merge04Part0010.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 320 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 320 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05104.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource05360.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource05600.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0010.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0020.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0040.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0080.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0160.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0161.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0081.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0162.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0163.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0041.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0082.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0164.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0165.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0083.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0166.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0167.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0021.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0042.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0084.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0168.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0169.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0085.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0170.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0171.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0043.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0086.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0172.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0173.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0087.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0174.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0175.source]

theorem eqMerge04Part0011 : EN.Certificate.ReplayResidualRows.Merge04Part0011.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 352 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 352 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05616.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource05872.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource06112.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0011.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0022.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0044.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0088.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0176.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0177.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0089.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0178.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0179.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0045.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0090.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0180.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0181.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0091.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0182.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0183.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0023.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0046.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0092.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0184.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0185.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0093.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0186.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0187.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0047.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0094.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0188.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0189.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0095.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0190.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0191.source]

theorem eqMerge04Part0012 : EN.Certificate.ReplayResidualRows.Merge04Part0012.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06128.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource06384.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource06624.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0012.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0024.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0048.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0096.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0192.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0193.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0097.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0194.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0195.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0049.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0098.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0196.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0197.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0099.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0198.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0199.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0025.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0050.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0100.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0200.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0201.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0101.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0202.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0203.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0051.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0102.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0204.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0205.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0103.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0206.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0207.source]

theorem eqMerge04Part0013 : EN.Certificate.ReplayResidualRows.Merge04Part0013.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 416 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 416 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06640.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource06896.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource07136.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0013.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0026.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0052.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0104.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0208.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0209.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0105.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0210.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0211.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0053.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0106.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0212.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0213.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0107.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0214.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0215.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0027.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0054.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0108.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0216.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0217.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0109.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0218.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0219.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0055.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0110.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0220.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0221.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0111.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0222.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0223.source]

theorem eqMerge04Part0014 : EN.Certificate.ReplayResidualRows.Merge04Part0014.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 448 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 448 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07152.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource07408.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource07648.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0014.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0028.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0056.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0112.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0224.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0225.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0113.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0226.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0227.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0057.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0114.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0228.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0229.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0115.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0230.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0231.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0029.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0058.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0116.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0232.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0233.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0117.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0234.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0235.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0059.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0118.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0236.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0237.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0119.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0238.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0239.source]

theorem eqMerge04Part0015 : EN.Certificate.ReplayResidualRows.Merge04Part0015.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 480 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 480 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07664.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource07920.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource08160.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0015.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0030.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0060.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0120.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0240.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0241.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0121.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0242.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0243.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0061.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0122.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0244.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0245.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0123.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0246.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0247.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0031.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0062.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0124.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0248.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0249.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0125.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0250.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0251.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0063.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0126.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0252.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0253.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0127.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0254.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0255.source]

theorem eqMerge04Part0016 : EN.Certificate.ReplayResidualRows.Merge04Part0016.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08176.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource08432.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource08672.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0016.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0032.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0064.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0128.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0256.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0257.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0129.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0258.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0259.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0065.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0130.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0260.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0261.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0131.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0262.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0263.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0033.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0066.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0132.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0264.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0265.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0133.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0266.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0267.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0067.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0134.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0268.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0269.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0135.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0270.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0271.source]

theorem eqMerge04Part0017 : EN.Certificate.ReplayResidualRows.Merge04Part0017.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 544 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 544 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08688.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource08944.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource09184.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0017.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0034.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0068.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0136.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0272.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0273.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0137.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0274.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0275.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0069.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0138.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0276.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0277.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0139.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0278.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0279.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0035.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0070.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0140.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0280.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0281.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0141.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0282.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0283.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0071.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0142.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0284.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0285.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0143.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0286.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0287.source]

theorem eqMerge04Part0018 : EN.Certificate.ReplayResidualRows.Merge04Part0018.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 576 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 576 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09200.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource09456.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource09696.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0018.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0036.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0072.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0144.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0288.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0289.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0145.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0290.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0291.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0073.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0146.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0292.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0293.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0147.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0294.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0295.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0037.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0074.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0148.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0296.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0297.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0149.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0298.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0299.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0075.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0150.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0300.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0301.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0151.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0302.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0303.source]

theorem eqMerge04Part0019 : EN.Certificate.ReplayResidualRows.Merge04Part0019.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 608 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 608 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09712.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource09968.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource10208.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0019.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0038.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0076.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0152.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0304.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0305.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0153.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0306.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0307.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0077.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0154.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0308.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0309.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0155.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0310.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0311.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0039.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0078.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0156.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0312.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0313.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0157.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0314.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0315.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0079.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0158.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0316.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0317.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0159.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0318.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0319.source]

theorem eqMerge04Part0020 : EN.Certificate.ReplayResidualRows.Merge04Part0020.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource10224.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource10480.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource10720.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0020.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0040.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0080.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0160.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0320.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0321.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0161.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0322.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0323.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0081.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0162.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0324.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0325.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0163.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0326.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0327.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0041.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0082.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0164.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0328.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0329.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0165.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0330.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0331.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0083.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0166.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0332.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0333.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0167.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0334.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0335.source]

theorem eqMerge04Part0021 : EN.Certificate.ReplayResidualRows.Merge04Part0021.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 672 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 672 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource10736.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource10992.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource11232.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0021.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0042.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0084.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0168.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0336.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0337.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0169.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0338.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0339.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0085.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0170.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0340.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0341.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0171.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0342.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0343.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0043.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0086.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0172.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0344.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0345.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0173.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0346.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0347.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0087.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0174.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0348.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0349.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0175.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0350.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0351.source]

theorem eqMerge04Part0022 : EN.Certificate.ReplayResidualRows.Merge04Part0022.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 704 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 704 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11248.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource11504.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource11744.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0022.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0044.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0088.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0176.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0352.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0353.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0177.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0354.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0355.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0089.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0178.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0356.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0357.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0179.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0358.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0359.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0045.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0090.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0180.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0360.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0361.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0181.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0362.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0363.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0091.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0182.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0364.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0365.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0183.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0366.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0367.source]

theorem eqMerge04Part0023 : EN.Certificate.ReplayResidualRows.Merge04Part0023.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 736 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 736 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11760.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource12016.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource12256.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0023.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0046.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0092.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0184.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0368.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0369.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0185.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0370.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0371.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0093.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0186.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0372.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0373.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0187.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0374.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0375.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0047.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0094.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0188.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0376.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0377.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0189.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0378.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0379.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0095.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0190.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0380.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0381.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0191.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0382.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0383.source]

theorem eqMerge04Part0024 : EN.Certificate.ReplayResidualRows.Merge04Part0024.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12272.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource12528.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource12768.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0024.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0048.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0096.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0192.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0384.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0385.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0193.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0386.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0387.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0097.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0194.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0388.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0389.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0195.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0390.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0391.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0049.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0098.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0196.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0392.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0393.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0197.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0394.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0395.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0099.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0198.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0396.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0397.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0199.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0398.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0399.source]

theorem eqMerge04Part0025 : EN.Certificate.ReplayResidualRows.Merge04Part0025.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 800 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 800 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12784.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource13040.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource13280.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0025.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0050.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0100.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0200.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0400.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0401.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0201.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0402.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0403.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0101.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0202.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0404.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0405.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0203.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0406.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0407.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0051.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0102.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0204.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0408.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0409.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0205.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0410.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0411.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0103.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0206.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0412.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0413.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0207.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0414.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0415.source]

theorem eqMerge04Part0026 : EN.Certificate.ReplayResidualRows.Merge04Part0026.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 832 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 832 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13296.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource13552.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource13792.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0026.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0052.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0104.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0208.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0416.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0417.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0209.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0418.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0419.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0105.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0210.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0420.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0421.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0211.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0422.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0423.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0053.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0106.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0212.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0424.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0425.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0213.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0426.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0427.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0107.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0214.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0428.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0429.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0215.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0430.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0431.source]

theorem eqMerge04Part0027 : EN.Certificate.ReplayResidualRows.Merge04Part0027.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 864 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 864 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13808.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource14064.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource14304.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0027.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0054.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0108.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0216.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0432.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0433.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0217.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0434.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0435.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0109.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0218.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0436.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0437.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0219.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0438.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0439.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0055.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0110.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0220.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0440.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0441.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0221.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0442.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0443.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0111.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0222.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0444.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0445.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0223.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0446.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0447.source]

theorem eqMerge04Part0028 : EN.Certificate.ReplayResidualRows.Merge04Part0028.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14320.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource14576.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource14816.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0028.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0056.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0112.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0224.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0448.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0449.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0225.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0450.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0451.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0113.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0226.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0452.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0453.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0227.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0454.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0455.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0057.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0114.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0228.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0456.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0457.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0229.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0458.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0459.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0115.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0230.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0460.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0461.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0231.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0462.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0463.source]

theorem eqMerge04Part0029 : EN.Certificate.ReplayResidualRows.Merge04Part0029.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 928 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 928 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14832.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource15088.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource15328.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0029.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0058.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0116.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0232.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0464.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0465.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0233.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0466.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0467.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0117.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0234.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0468.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0469.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0235.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0470.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0471.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0059.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0118.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0236.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0472.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0473.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0237.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0474.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0475.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0119.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0238.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0476.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0477.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0239.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0478.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0479.source]

theorem eqMerge04Part0030 : EN.Certificate.ReplayResidualRows.Merge04Part0030.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 960 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 960 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15344.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource15600.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource15840.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0030.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0060.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0120.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0240.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0480.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0481.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0241.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0482.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0483.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0121.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0242.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0484.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0485.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0243.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0486.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0487.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0061.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0122.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0244.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0488.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0489.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0245.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0490.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0491.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0123.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0246.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0492.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0493.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0247.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0494.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0495.source]

theorem eqMerge04Part0031 : EN.Certificate.ReplayResidualRows.Merge04Part0031.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 992 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 992 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15856.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource16112.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource16352.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0031.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0062.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0124.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0248.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0496.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0497.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0249.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0498.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0499.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0125.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0250.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0500.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0501.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0251.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0502.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0503.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0063.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0126.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0252.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0504.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0505.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0253.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0506.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0507.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0127.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0254.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0508.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0509.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0255.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0510.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0511.source]

theorem eqMerge04Part0032 : EN.Certificate.ReplayResidualRows.Merge04Part0032.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16368.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource16624.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource16864.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0032.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0064.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0128.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0256.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0512.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0513.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0257.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0514.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0515.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0129.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0258.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0516.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0517.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0259.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0518.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0519.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0065.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0130.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0260.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0520.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0521.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0261.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0522.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0523.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0131.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0262.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0524.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0525.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0263.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0526.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0527.source]

theorem eqMerge04Part0033 : EN.Certificate.ReplayResidualRows.Merge04Part0033.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1056 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1056 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16880.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource17136.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource17376.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0033.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0066.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0132.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0264.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0528.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0529.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0265.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0530.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0531.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0133.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0266.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0532.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0533.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0267.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0534.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0535.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0067.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0134.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0268.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0536.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0537.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0269.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0538.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0539.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0135.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0270.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0540.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0541.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0271.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0542.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0543.source]

theorem eqMerge04Part0034 : EN.Certificate.ReplayResidualRows.Merge04Part0034.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1088 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1088 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17392.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource17648.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource17888.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0034.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0068.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0136.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0272.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0544.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0545.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0273.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0546.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0547.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0137.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0274.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0548.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0549.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0275.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0550.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0551.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0069.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0138.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0276.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0552.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0553.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0277.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0554.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0555.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0139.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0278.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0556.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0557.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0279.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0558.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0559.source]

theorem eqMerge04Part0035 : EN.Certificate.ReplayResidualRows.Merge04Part0035.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1120 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1120 32 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17904.source,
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
      EN.Certificate.ReplayResidualRows.DegreeSource18160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18224.source,
      EN.Certificate.ReplayResidualRows.BlockSource000.source,
      EN.Certificate.ReplayResidualRows.BlockSource001.source,
      EN.Certificate.ReplayResidualRows.BlockSource002.source,
      EN.Certificate.ReplayResidualRows.BlockSource003Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource003Rows008Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource004Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource004Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource004Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource004Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource004Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows000Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0035.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0070.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0140.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0280.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0560.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0561.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0281.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0562.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0563.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0141.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0282.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0564.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0565.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0283.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0566.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0567.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0071.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0142.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0284.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0568.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0569.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0285.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0570.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0571.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0143.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0286.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0572.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0573.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0287.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0574.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0575.source]

theorem eqMerge04Part0036 : EN.Certificate.ReplayResidualRows.Merge04Part0036.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource005Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows016Count007.source,
      EN.Certificate.ReplayResidualRows.BlockSource007.source,
      EN.Certificate.ReplayResidualRows.BlockSource008.source,
      EN.Certificate.ReplayResidualRows.BlockSource009Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource009Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource009Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource009Rows024Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource010.source,
      EN.Certificate.ReplayResidualRows.BlockSource011Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource011Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource012Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource012Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource013Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource013Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource013Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource013Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource013Rows032Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource014Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource014Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource014Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource014Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource014Rows032Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource015Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource015Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource015Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource015Rows024Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0036.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0072.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0144.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0288.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0576.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0577.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0289.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0578.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0579.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0145.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0290.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0580.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0581.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0291.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0582.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0583.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0073.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0146.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0292.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0584.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0585.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0293.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0586.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0587.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0147.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0294.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0588.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0589.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0295.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0590.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0591.source]

theorem eqMerge04Part0037 : EN.Certificate.ReplayResidualRows.Merge04Part0037.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1184 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1184 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource015Rows032Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource016Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource017Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource018Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource019Rows048Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0037.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0074.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0148.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0296.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0592.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0593.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0297.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0594.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0595.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0149.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0298.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0596.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0597.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0299.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0598.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0599.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0075.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0150.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0300.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0600.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0601.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0301.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0602.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0603.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0151.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0302.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0604.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0605.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0303.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0606.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0607.source]

theorem eqMerge04Part0038 : EN.Certificate.ReplayResidualRows.Merge04Part0038.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1216 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1216 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource019Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource020Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource021Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource022Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows048Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0038.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0076.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0152.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0304.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0608.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0609.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0305.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0610.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0611.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0153.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0306.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0612.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0613.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0307.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0614.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0615.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0077.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0154.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0308.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0616.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0617.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0309.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0618.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0619.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0155.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0310.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0620.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0621.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0311.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0622.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0623.source]

theorem eqMerge04Part0039 : EN.Certificate.ReplayResidualRows.Merge04Part0039.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1248 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1248 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource023Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource024Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource025Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource026Rows056Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource027Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource027Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource027Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource027Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource027Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows008Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0039.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0078.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0156.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0312.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0624.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0625.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0313.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0626.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0627.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0157.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0314.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0628.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0629.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0315.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0630.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0631.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0079.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0158.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0316.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0632.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0633.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0317.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0634.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0635.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0159.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0318.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0636.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0637.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0319.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0638.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0639.source]

theorem eqMerge04Part0040 : EN.Certificate.ReplayResidualRows.Merge04Part0040.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource028Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource028Rows064Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource029Rows064Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource030Rows064Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows048Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0040.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0080.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0160.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0320.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0640.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0641.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0321.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0642.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0643.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0161.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0322.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0644.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0645.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0323.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0646.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0647.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0081.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0162.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0324.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0648.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0649.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0325.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0650.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0651.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0163.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0326.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0652.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0653.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0327.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0654.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0655.source]

theorem eqMerge04Part0041 : EN.Certificate.ReplayResidualRows.Merge04Part0041.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1312 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1312 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource031Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows064Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource032Rows064Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource033Rows056Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource034.source,
      EN.Certificate.ReplayResidualRows.BlockSource035.source,
      EN.Certificate.ReplayResidualRows.BlockSource036.source,
      EN.Certificate.ReplayResidualRows.BlockSource037Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource037Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource037Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource037Rows024Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource038Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource038Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource038Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource038Rows024Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource039Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource039Rows008Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0041.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0082.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0164.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0328.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0656.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0657.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0329.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0658.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0659.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0165.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0330.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0660.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0661.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0331.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0662.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0663.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0083.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0166.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0332.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0664.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0665.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0333.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0666.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0667.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0167.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0334.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0668.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0669.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0335.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0670.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0671.source]

theorem eqMerge04Part0042 : EN.Certificate.ReplayResidualRows.Merge04Part0042.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1344 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1344 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource039Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource039Rows024Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource040Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource040Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource040Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource040Rows024Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource041.source,
      EN.Certificate.ReplayResidualRows.BlockSource042.source,
      EN.Certificate.ReplayResidualRows.BlockSource043.source,
      EN.Certificate.ReplayResidualRows.BlockSource044.source,
      EN.Certificate.ReplayResidualRows.BlockSource045.source,
      EN.Certificate.ReplayResidualRows.BlockSource046.source,
      EN.Certificate.ReplayResidualRows.BlockSource047.source,
      EN.Certificate.ReplayResidualRows.BlockSource048.source,
      EN.Certificate.ReplayResidualRows.BlockSource049.source,
      EN.Certificate.ReplayResidualRows.BlockSource050.source,
      EN.Certificate.ReplayResidualRows.BlockSource051Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource051Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource051Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource051Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource052Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource052Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource052Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource052Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource052Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource053Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource053Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource053Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource053Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource053Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows008Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0042.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0084.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0168.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0336.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0672.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0673.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0337.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0674.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0675.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0169.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0338.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0676.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0677.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0339.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0678.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0679.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0085.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0170.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0340.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0680.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0681.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0341.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0682.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0683.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0171.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0342.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0684.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0685.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0343.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0686.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0687.source]

theorem eqMerge04Part0043 : EN.Certificate.ReplayResidualRows.Merge04Part0043.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1376 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1376 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource054Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource056Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource056Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource056Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource056Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource056Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource057Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource057Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource057Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource057Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource057Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource058Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource058Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource058Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource058Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource058Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource059Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource059Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource060.source,
      EN.Certificate.ReplayResidualRows.BlockSource061.source,
      EN.Certificate.ReplayResidualRows.BlockSource062.source,
      EN.Certificate.ReplayResidualRows.BlockSource063Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource063Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource063Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource063Rows024Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0043.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0086.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0172.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0344.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0688.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0689.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0345.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0690.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0691.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0173.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0346.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0692.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0693.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0347.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0694.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0695.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0087.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0174.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0348.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0696.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0697.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0349.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0698.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0699.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0175.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0350.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0700.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0701.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0351.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0702.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0703.source]

theorem eqMerge04Part0044 : EN.Certificate.ReplayResidualRows.Merge04Part0044.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource064.source,
      EN.Certificate.ReplayResidualRows.BlockSource065.source,
      EN.Certificate.ReplayResidualRows.BlockSource066.source,
      EN.Certificate.ReplayResidualRows.BlockSource067.source,
      EN.Certificate.ReplayResidualRows.BlockSource068.source,
      EN.Certificate.ReplayResidualRows.BlockSource069.source,
      EN.Certificate.ReplayResidualRows.BlockSource070Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource070Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource070Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource070Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource070Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource071Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource071Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource071Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource071Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource071Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource072Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource072Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource072Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource072Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource072Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource073Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource073Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource073Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource073Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource073Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource074Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource074Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource074Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource074Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource074Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource075Rows000Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0044.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0088.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0176.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0352.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0704.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0705.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0353.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0706.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0707.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0177.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0354.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0708.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0709.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0355.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0710.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0711.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0089.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0178.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0356.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0712.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0713.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0357.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0714.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0715.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0179.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0358.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0716.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0717.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0359.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0718.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0719.source]

theorem eqMerge04Part0045 : EN.Certificate.ReplayResidualRows.Merge04Part0045.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1440 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1440 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource075Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource075Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource075Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource075Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource076Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource076Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource076Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource076Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource076Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource077Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource077Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource078.source,
      EN.Certificate.ReplayResidualRows.BlockSource079.source,
      EN.Certificate.ReplayResidualRows.BlockSource080.source,
      EN.Certificate.ReplayResidualRows.BlockSource081Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource081Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource081Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource081Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource082.source,
      EN.Certificate.ReplayResidualRows.BlockSource083.source,
      EN.Certificate.ReplayResidualRows.BlockSource084.source,
      EN.Certificate.ReplayResidualRows.BlockSource085.source,
      EN.Certificate.ReplayResidualRows.BlockSource086.source,
      EN.Certificate.ReplayResidualRows.BlockSource087.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows016Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0045.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0090.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0180.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0360.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0720.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0721.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0361.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0722.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0723.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0181.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0362.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0724.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0725.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0363.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0726.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0727.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0091.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0182.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0364.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0728.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0729.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0365.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0730.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0731.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0183.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0366.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0732.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0733.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0367.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0734.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0735.source]

theorem eqMerge04Part0046 : EN.Certificate.ReplayResidualRows.Merge04Part0046.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1472 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1472 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource089Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource090Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource090Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource090Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource090Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource090Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource091Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource091Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource091Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource091Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource091Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource092Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource092Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource092Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource092Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource092Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource093Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource093Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource093Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource093Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource093Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource094Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource094Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource094Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource094Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource094Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource095Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource095Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource096.source,
      EN.Certificate.ReplayResidualRows.BlockSource097.source,
      EN.Certificate.ReplayResidualRows.BlockSource098Rows000Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0046.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0092.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0184.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0368.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0736.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0737.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0369.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0738.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0739.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0185.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0370.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0740.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0741.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0371.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0742.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0743.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0093.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0186.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0372.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0744.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0745.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0373.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0746.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0747.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0187.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0374.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0748.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0749.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0375.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0750.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0751.source]

theorem eqMerge04Part0047 : EN.Certificate.ReplayResidualRows.Merge04Part0047.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1504 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1504 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource098Rows008Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource099Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource099Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource099Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource099Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource099Rows032Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource100.source,
      EN.Certificate.ReplayResidualRows.BlockSource101.source,
      EN.Certificate.ReplayResidualRows.BlockSource102Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource102Rows008Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource103.source,
      EN.Certificate.ReplayResidualRows.BlockSource104Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource104Rows008Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource105Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource105Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource105Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource105Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource105Rows032Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource106.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource107Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource108.source,
      EN.Certificate.ReplayResidualRows.BlockSource109Upper.source,
      EN.Certificate.ReplayResidualRows.BlockSource110.source,
      EN.Certificate.ReplayResidualRows.BlockSource111Upper.source,
      EN.Certificate.ReplayResidualRows.BlockSource112.source,
      EN.Certificate.ReplayResidualRows.BlockSource113.source,
      EN.Certificate.ReplayResidualRows.BlockSource114.source] :=
    windowEntriesPage 47 32 AssemblyComposedAtoms.page047
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0047.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0094.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0188.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0376.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0752.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0753.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0377.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0754.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0755.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0189.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0378.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0756.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0757.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0379.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0758.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0759.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0095.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0190.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0380.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0760.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0761.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0381.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0762.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0763.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0191.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0382.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0764.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0765.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0383.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0766.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0767.source]

theorem eqMerge04Part0048 : EN.Certificate.ReplayResidualRows.Merge04Part0048.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource115.source,
      EN.Certificate.ReplayResidualRows.BlockSource116.source,
      EN.Certificate.ReplayResidualRows.BlockSource117.source,
      EN.Certificate.ReplayResidualRows.BlockSource118.source,
      EN.Certificate.ReplayResidualRows.BlockSource119.source,
      EN.Certificate.ReplayResidualRows.BlockSource120.source,
      EN.Certificate.ReplayResidualRows.BlockSource121.source,
      EN.Certificate.ReplayResidualRows.BlockSource122.source,
      EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource124.source,
      EN.Certificate.ReplayResidualRows.BlockSource125.source,
      EN.Certificate.ReplayResidualRows.BlockSource126.source,
      EN.Certificate.ReplayResidualRows.BlockSource127.source,
      EN.Certificate.ReplayResidualRows.BlockSource128.source,
      EN.Certificate.ReplayResidualRows.BlockSource129.source,
      EN.Certificate.ReplayResidualRows.BlockSource130.source,
      EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource132.source,
      EN.Certificate.ReplayResidualRows.BlockSource133.source,
      EN.Certificate.ReplayResidualRows.BlockSource134.source,
      EN.Certificate.ReplayResidualRows.BlockSource135.source,
      EN.Certificate.ReplayResidualRows.BlockSource136.source,
      EN.Certificate.ReplayResidualRows.BlockSource137.source,
      EN.Certificate.ReplayResidualRows.BlockSource138.source,
      EN.Certificate.ReplayResidualRows.BlockSource139Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource139Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows024Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0048.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0096.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0192.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0384.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0768.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0769.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0385.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0770.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0771.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0193.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0386.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0772.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0773.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0387.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0774.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0775.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0097.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0194.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0388.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0776.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0777.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0389.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0778.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0779.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0195.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0390.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0780.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0781.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0391.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0782.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0783.source]

theorem eqMerge04Part0049 : EN.Certificate.ReplayResidualRows.Merge04Part0049.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1568 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1568 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource140Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource141.source,
      EN.Certificate.ReplayResidualRows.BlockSource142.source,
      EN.Certificate.ReplayResidualRows.BlockSource143.source,
      EN.Certificate.ReplayResidualRows.BlockSource144.source,
      EN.Certificate.ReplayResidualRows.BlockSource145.source,
      EN.Certificate.ReplayResidualRows.BlockSource146.source,
      EN.Certificate.ReplayResidualRows.BlockSource147.source,
      EN.Certificate.ReplayResidualRows.BlockSource148Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource148Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource149.source,
      EN.Certificate.ReplayResidualRows.BlockSource150.source,
      EN.Certificate.ReplayResidualRows.BlockSource151.source,
      EN.Certificate.ReplayResidualRows.BlockSource152.source,
      EN.Certificate.ReplayResidualRows.BlockSource153.source,
      EN.Certificate.ReplayResidualRows.BlockSource154.source,
      EN.Certificate.ReplayResidualRows.BlockSource155Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource155Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource156.source,
      EN.Certificate.ReplayResidualRows.BlockSource157Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource157Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource157Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource157Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource157Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource158.source,
      EN.Certificate.ReplayResidualRows.BlockSource159.source,
      EN.Certificate.ReplayResidualRows.BlockSource160.source,
      EN.Certificate.ReplayResidualRows.BlockSource161.source,
      EN.Certificate.ReplayResidualRows.BlockSource162.source,
      EN.Certificate.ReplayResidualRows.BlockSource163.source,
      EN.Certificate.ReplayResidualRows.BlockSource164Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource164Rows008Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0049.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0098.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0196.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0392.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0784.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0785.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0393.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0786.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0787.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0197.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0394.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0788.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0789.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0395.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0790.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0791.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0099.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0198.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0396.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0792.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0793.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0397.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0794.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0795.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0199.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0398.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0796.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0797.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0399.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0798.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0799.source]

theorem eqMerge04Part0050 : EN.Certificate.ReplayResidualRows.Merge04Part0050.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1600 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1600 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource165.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource167.source,
      EN.Certificate.ReplayResidualRows.BlockSource168.source,
      EN.Certificate.ReplayResidualRows.BlockSource169.source,
      EN.Certificate.ReplayResidualRows.BlockSource170.source,
      EN.Certificate.ReplayResidualRows.BlockSource171.source,
      EN.Certificate.ReplayResidualRows.BlockSource172.source,
      EN.Certificate.ReplayResidualRows.BlockSource173.source,
      EN.Certificate.ReplayResidualRows.BlockSource174Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource174Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource175.source,
      EN.Certificate.ReplayResidualRows.BlockSource176.source,
      EN.Certificate.ReplayResidualRows.BlockSource177.source,
      EN.Certificate.ReplayResidualRows.BlockSource178.source,
      EN.Certificate.ReplayResidualRows.BlockSource179.source,
      EN.Certificate.ReplayResidualRows.BlockSource180.source,
      EN.Certificate.ReplayResidualRows.BlockSource181.source,
      EN.Certificate.ReplayResidualRows.BlockSource182Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource182Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource183Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource183Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource183Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource183Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource183Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource184.source,
      EN.Certificate.ReplayResidualRows.BlockSource185.source,
      EN.Certificate.ReplayResidualRows.BlockSource186.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0050.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0100.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0200.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0400.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0800.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0801.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0401.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0802.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0803.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0201.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0402.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0804.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0805.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0403.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0806.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0807.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0101.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0202.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0404.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0808.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0809.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0405.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0810.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0811.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0203.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0406.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0812.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0813.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0407.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0814.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0815.source]

theorem eqMerge04Part0051 : EN.Certificate.ReplayResidualRows.Merge04Part0051.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1632 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1632 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource187.source,
      EN.Certificate.ReplayResidualRows.BlockSource188.source,
      EN.Certificate.ReplayResidualRows.BlockSource189.source,
      EN.Certificate.ReplayResidualRows.BlockSource190.source,
      EN.Certificate.ReplayResidualRows.BlockSource191Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource191Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource192Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource192Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource192Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource192Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource192Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource193.source,
      EN.Certificate.ReplayResidualRows.BlockSource194Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource194Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource194Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource194Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource194Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource195.source,
      EN.Certificate.ReplayResidualRows.BlockSource196.source,
      EN.Certificate.ReplayResidualRows.BlockSource197.source,
      EN.Certificate.ReplayResidualRows.BlockSource198Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource198Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource199Rows040Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource200.source,
      EN.Certificate.ReplayResidualRows.BlockSource201.source,
      EN.Certificate.ReplayResidualRows.BlockSource202.source,
      EN.Certificate.ReplayResidualRows.BlockSource203.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0051.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0102.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0204.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0408.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0816.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0817.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0409.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0818.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0819.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0205.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0410.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0820.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0821.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0411.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0822.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0823.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0103.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0206.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0412.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0824.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0825.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0413.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0826.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0827.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0207.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0414.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0828.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0829.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0415.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0830.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0831.source]

theorem eqMerge04Part0052 : EN.Certificate.ReplayResidualRows.Merge04Part0052.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource204.source,
      EN.Certificate.ReplayResidualRows.BlockSource205.source,
      EN.Certificate.ReplayResidualRows.BlockSource206.source,
      EN.Certificate.ReplayResidualRows.BlockSource207Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource207Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource208.source,
      EN.Certificate.ReplayResidualRows.BlockSource209.source,
      EN.Certificate.ReplayResidualRows.BlockSource210.source,
      EN.Certificate.ReplayResidualRows.BlockSource211.source,
      EN.Certificate.ReplayResidualRows.BlockSource212.source,
      EN.Certificate.ReplayResidualRows.BlockSource213.source,
      EN.Certificate.ReplayResidualRows.BlockSource214Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource214Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource215.source,
      EN.Certificate.ReplayResidualRows.BlockSource216Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource216Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource216Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource216Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource216Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource217.source,
      EN.Certificate.ReplayResidualRows.BlockSource218.source,
      EN.Certificate.ReplayResidualRows.BlockSource219.source,
      EN.Certificate.ReplayResidualRows.BlockSource220Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource220Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource221Rows040Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource222.source,
      EN.Certificate.ReplayResidualRows.BlockSource223.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0052.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0104.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0208.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0416.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0832.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0833.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0417.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0834.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0835.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0209.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0418.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0836.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0837.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0419.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0838.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0839.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0105.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0210.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0420.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0840.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0841.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0421.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0842.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0843.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0211.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0422.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0844.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0845.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0423.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0846.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0847.source]

theorem eqMerge04Part0053 : EN.Certificate.ReplayResidualRows.Merge04Part0053.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource224.source,
      EN.Certificate.ReplayResidualRows.BlockSource225.source,
      EN.Certificate.ReplayResidualRows.BlockSource226.source,
      EN.Certificate.ReplayResidualRows.BlockSource227.source,
      EN.Certificate.ReplayResidualRows.BlockSource228.source,
      EN.Certificate.ReplayResidualRows.BlockSource229Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource229Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource230Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource230Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource230Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource230Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource230Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource231.source,
      EN.Certificate.ReplayResidualRows.BlockSource232Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource232Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource232Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource232Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource232Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource233.source,
      EN.Certificate.ReplayResidualRows.BlockSource234.source,
      EN.Certificate.ReplayResidualRows.BlockSource235.source,
      EN.Certificate.ReplayResidualRows.BlockSource236.source,
      EN.Certificate.ReplayResidualRows.BlockSource237.source,
      EN.Certificate.ReplayResidualRows.BlockSource238.source,
      EN.Certificate.ReplayResidualRows.BlockSource239Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource239Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource240.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows032Count001.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0053.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0106.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0212.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0424.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0848.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0849.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0425.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0850.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0851.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0213.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0426.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0852.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0853.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0427.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0854.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0855.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0107.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0214.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0428.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0856.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0857.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0429.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0858.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0859.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0215.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0430.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0860.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0861.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0431.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0862.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0863.source]

theorem eqMerge04Part0054 : EN.Certificate.ReplayResidualRows.Merge04Part0054.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1728 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1728 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource242.source,
      EN.Certificate.ReplayResidualRows.BlockSource243.source,
      EN.Certificate.ReplayResidualRows.BlockSource244.source,
      EN.Certificate.ReplayResidualRows.BlockSource245.source,
      EN.Certificate.ReplayResidualRows.BlockSource246.source,
      EN.Certificate.ReplayResidualRows.BlockSource247.source,
      EN.Certificate.ReplayResidualRows.BlockSource248.source,
      EN.Certificate.ReplayResidualRows.BlockSource249Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource249Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource250.source,
      EN.Certificate.ReplayResidualRows.BlockSource251.source,
      EN.Certificate.ReplayResidualRows.BlockSource252.source,
      EN.Certificate.ReplayResidualRows.BlockSource253Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource253Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource254Rows040Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource255.source,
      EN.Certificate.ReplayResidualRows.BlockSource256.source,
      EN.Certificate.ReplayResidualRows.BlockSource257.source,
      EN.Certificate.ReplayResidualRows.BlockSource258.source,
      EN.Certificate.ReplayResidualRows.BlockSource259.source,
      EN.Certificate.ReplayResidualRows.BlockSource260.source,
      EN.Certificate.ReplayResidualRows.BlockSource261Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource261Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource262.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows016Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0054.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0108.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0216.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0432.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0864.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0865.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0433.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0866.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0867.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0217.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0434.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0868.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0869.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0435.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0870.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0871.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0109.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0218.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0436.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0872.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0873.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0437.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0874.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0875.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0219.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0438.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0876.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0877.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0439.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0878.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0879.source]

theorem eqMerge04Part0055 : EN.Certificate.ReplayResidualRows.Merge04Part0055.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1760 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1760 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource263Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource264.source,
      EN.Certificate.ReplayResidualRows.BlockSource265.source,
      EN.Certificate.ReplayResidualRows.BlockSource266.source,
      EN.Certificate.ReplayResidualRows.BlockSource267.source,
      EN.Certificate.ReplayResidualRows.BlockSource268.source,
      EN.Certificate.ReplayResidualRows.BlockSource269.source,
      EN.Certificate.ReplayResidualRows.BlockSource270Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource270Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource271.source,
      EN.Certificate.ReplayResidualRows.BlockSource272Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource272Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource272Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource272Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource272Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource273.source,
      EN.Certificate.ReplayResidualRows.BlockSource274Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource274Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource274Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource274Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource274Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource275.source,
      EN.Certificate.ReplayResidualRows.BlockSource276.source,
      EN.Certificate.ReplayResidualRows.BlockSource277.source,
      EN.Certificate.ReplayResidualRows.BlockSource278.source,
      EN.Certificate.ReplayResidualRows.BlockSource279.source,
      EN.Certificate.ReplayResidualRows.BlockSource280.source,
      EN.Certificate.ReplayResidualRows.BlockSource281Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource281Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource282.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows000Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0055.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0110.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0220.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0440.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0880.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0881.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0441.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0882.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0883.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0221.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0442.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0884.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0885.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0443.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0886.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0887.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0111.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0222.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0444.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0888.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0889.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0445.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0890.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0891.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0223.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0446.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0892.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0893.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0447.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0894.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0895.source]

theorem eqMerge04Part0056 : EN.Certificate.ReplayResidualRows.Merge04Part0056.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource283Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource284.source,
      EN.Certificate.ReplayResidualRows.BlockSource285.source,
      EN.Certificate.ReplayResidualRows.BlockSource286.source,
      EN.Certificate.ReplayResidualRows.BlockSource287.source,
      EN.Certificate.ReplayResidualRows.BlockSource288.source,
      EN.Certificate.ReplayResidualRows.BlockSource289.source,
      EN.Certificate.ReplayResidualRows.BlockSource290Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource290Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource291.source,
      EN.Certificate.ReplayResidualRows.BlockSource292Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource292Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource292Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource292Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource292Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource293.source,
      EN.Certificate.ReplayResidualRows.BlockSource294Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource294Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource294Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource294Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource294Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource295.source,
      EN.Certificate.ReplayResidualRows.BlockSource296.source,
      EN.Certificate.ReplayResidualRows.BlockSource297Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource297Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows024Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0056.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0112.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0224.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0448.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0896.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0897.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0449.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0898.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0899.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0225.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0450.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0900.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0901.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0451.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0902.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0903.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0113.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0226.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0452.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0904.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0905.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0453.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0906.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0907.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0227.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0454.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0908.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0909.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0455.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0910.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0911.source]

theorem eqMerge04Part0057 : EN.Certificate.ReplayResidualRows.Merge04Part0057.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1824 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1824 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource298Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource299.source,
      EN.Certificate.ReplayResidualRows.BlockSource300.source,
      EN.Certificate.ReplayResidualRows.BlockSource301.source,
      EN.Certificate.ReplayResidualRows.BlockSource302.source,
      EN.Certificate.ReplayResidualRows.BlockSource303Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource303Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource304.source,
      EN.Certificate.ReplayResidualRows.BlockSource305Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource305Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource306Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource306Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource306Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource306Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource306Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource307.source,
      EN.Certificate.ReplayResidualRows.BlockSource308Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource308Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource309Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource309Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource309Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource309Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource309Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows064Count008.source] :=
    windowEntriesPage 57 32 AssemblyComposedAtoms.page057
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0057.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0114.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0228.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0456.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0912.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0913.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0457.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0914.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0915.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0229.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0458.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0916.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0917.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0459.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0918.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0919.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0115.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0230.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0460.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0920.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0921.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0461.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0922.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0923.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0231.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0462.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0924.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0925.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0463.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0926.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0927.source]

theorem eqMerge04Part0058 : EN.Certificate.ReplayResidualRows.Merge04Part0058.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1856 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1856 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource310Rows072Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows080Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows088Count007.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource312.source,
      EN.Certificate.ReplayResidualRows.BlockSource313.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource314Rows048Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource315.source,
      EN.Certificate.ReplayResidualRows.BlockSource316.source,
      EN.Certificate.ReplayResidualRows.BlockSource317.source,
      EN.Certificate.ReplayResidualRows.BlockSource318.source,
      EN.Certificate.ReplayResidualRows.BlockSource319Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource319Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource321.source,
      EN.Certificate.ReplayResidualRows.BlockSource322Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource322Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource323Rows000Count008.source] :=
    windowEntriesPage 58 32 AssemblyComposedAtoms.page058
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0058.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0116.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0232.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0464.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0928.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0929.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0465.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0930.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0931.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0233.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0466.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0932.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0933.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0467.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0934.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0935.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0117.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0234.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0468.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0936.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0937.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0469.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0938.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0939.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0235.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0470.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0940.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0941.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0471.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0942.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0943.source]

theorem eqMerge04Part0059 : EN.Certificate.ReplayResidualRows.Merge04Part0059.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1888 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1888 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource323Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource323Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource323Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource323Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows064Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows072Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows080Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource324Rows088Count007.source,
      EN.Certificate.ReplayResidualRows.BlockSource325.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource326Rows048Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows056Count008.source] :=
    windowEntriesPage 59 32 AssemblyComposedAtoms.page059
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0059.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0118.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0236.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0472.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0944.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0945.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0473.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0946.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0947.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0237.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0474.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0948.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0949.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0475.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0950.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0951.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0119.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0238.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0476.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0952.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0953.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0477.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0954.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0955.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0239.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0478.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0956.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0957.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0479.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0958.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0959.source]

theorem eqMerge04Part0060 : EN.Certificate.ReplayResidualRows.Merge04Part0060.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1920 32 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1920 32 = [
      EN.Certificate.ReplayResidualRows.BlockSource327Rows064Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows072Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows080Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows088Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows096Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows104Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.source,
      EN.Certificate.ReplayResidualRows.BlockSource328.source,
      EN.Certificate.ReplayResidualRows.BlockSource329.source,
      EN.Certificate.ReplayResidualRows.BlockSource330.source,
      EN.Certificate.ReplayResidualRows.BlockSource331.source,
      EN.Certificate.ReplayResidualRows.BlockSource332.source,
      EN.Certificate.ReplayResidualRows.BlockSource333.source,
      EN.Certificate.ReplayResidualRows.BlockSource334.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows032Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows040Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.source,
      EN.Certificate.ReplayResidualRows.BlockSource336.source,
      EN.Certificate.ReplayResidualRows.BlockSource337.source,
      EN.Certificate.ReplayResidualRows.BlockSource338.source,
      EN.Certificate.ReplayResidualRows.BlockSource339.source,
      EN.Certificate.ReplayResidualRows.BlockSource340.source,
      EN.Certificate.ReplayResidualRows.BlockSource341.source,
      EN.Certificate.ReplayResidualRows.BlockSource342.source,
      EN.Certificate.ReplayResidualRows.BlockSource343.source,
      EN.Certificate.ReplayResidualRows.BlockSource344.source,
      EN.Certificate.ReplayResidualRows.BlockSource345.source,
      EN.Certificate.ReplayResidualRows.BlockSource346Upper.source] :=
    windowEntriesPage 60 32 AssemblyComposedAtoms.page060
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge04Part0060.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0120.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0240.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0480.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0960.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0961.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0481.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0962.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0963.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0241.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0482.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0964.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0965.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0483.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0966.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0967.source,
    EN.Certificate.ReplayResidualRows.Merge03Part0121.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0242.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0484.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0968.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0969.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0485.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0970.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0971.source,
    EN.Certificate.ReplayResidualRows.Merge02Part0243.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0486.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0972.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0973.source,
    EN.Certificate.ReplayResidualRows.Merge01Part0487.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0974.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0975.source]

theorem eqMerge01Part0488 : EN.Certificate.ReplayResidualRows.Merge01Part0488.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1952 4 := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1952 4 = [
      EN.Certificate.ReplayResidualRows.BlockSource347.source,
      EN.Certificate.ReplayResidualRows.BlockSource348.source,
      EN.Certificate.ReplayResidualRows.BlockSource349.source,
      EN.Certificate.ReplayResidualRows.BlockSource350.source] :=
    windowEntriesPage 61 4 AssemblyComposedAtoms.page061
      (by checked_rfl) (by checked_rfl) (by decide)
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    EN.Certificate.ReplayResidualRows.Merge01Part0488.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0976.source,
    EN.Certificate.ReplayResidualRows.Merge00Part0977.source]

end EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier
end
end

/- EN.Certificate.ReplayResidualRows.AssemblyComposedSource -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedSource


theorem eqMerge05Part0000 : EN.Certificate.ReplayResidualRows.Merge05Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0000.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0000,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 32 32).symm

theorem eqMerge05Part0001 : EN.Certificate.ReplayResidualRows.Merge05Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 64 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0001.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0002,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0003] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 64 32 32).symm

theorem eqMerge06Part0000 : EN.Certificate.ReplayResidualRows.Merge06Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0000.source, eqMerge05Part0000,
    eqMerge05Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 64 64).symm

theorem eqMerge05Part0002 : EN.Certificate.ReplayResidualRows.Merge05Part0002.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0002.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0004,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0005] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 32 32).symm

theorem eqMerge05Part0003 : EN.Certificate.ReplayResidualRows.Merge05Part0003.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 192 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0003.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0006,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0007] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 192 32 32).symm

theorem eqMerge06Part0001 : EN.Certificate.ReplayResidualRows.Merge06Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0001.source, eqMerge05Part0002,
    eqMerge05Part0003] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 128 64 64).symm

theorem eqMerge07Part0000 : EN.Certificate.ReplayResidualRows.Merge07Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0000.source, eqMerge06Part0000,
    eqMerge06Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 128 128).symm

theorem eqMerge05Part0004 : EN.Certificate.ReplayResidualRows.Merge05Part0004.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0004.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0008,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0009] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 32 32).symm

theorem eqMerge05Part0005 : EN.Certificate.ReplayResidualRows.Merge05Part0005.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 320 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0005.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0010,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0011] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 320 32 32).symm

theorem eqMerge06Part0002 : EN.Certificate.ReplayResidualRows.Merge06Part0002.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0002.source, eqMerge05Part0004,
    eqMerge05Part0005] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 64 64).symm

theorem eqMerge05Part0006 : EN.Certificate.ReplayResidualRows.Merge05Part0006.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0006.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0012,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0013] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 32 32).symm

theorem eqMerge05Part0007 : EN.Certificate.ReplayResidualRows.Merge05Part0007.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 448 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0007.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0014,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0015] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 448 32 32).symm

theorem eqMerge06Part0003 : EN.Certificate.ReplayResidualRows.Merge06Part0003.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0003.source, eqMerge05Part0006,
    eqMerge05Part0007] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 384 64 64).symm

theorem eqMerge07Part0001 : EN.Certificate.ReplayResidualRows.Merge07Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0001.source, eqMerge06Part0002,
    eqMerge06Part0003] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 256 128 128).symm

theorem eqMerge08Part0000 : EN.Certificate.ReplayResidualRows.Merge08Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 512 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0000.source, eqMerge07Part0000,
    eqMerge07Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 256 256).symm

theorem eqMerge05Part0008 : EN.Certificate.ReplayResidualRows.Merge05Part0008.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0008.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0016,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0017] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 32 32).symm

theorem eqMerge05Part0009 : EN.Certificate.ReplayResidualRows.Merge05Part0009.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 576 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0009.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0018,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0019] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 576 32 32).symm

theorem eqMerge06Part0004 : EN.Certificate.ReplayResidualRows.Merge06Part0004.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0004.source, eqMerge05Part0008,
    eqMerge05Part0009] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 64 64).symm

theorem eqMerge05Part0010 : EN.Certificate.ReplayResidualRows.Merge05Part0010.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0010.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0020,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0021] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 32 32).symm

theorem eqMerge05Part0011 : EN.Certificate.ReplayResidualRows.Merge05Part0011.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 704 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0011.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0022,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0023] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 704 32 32).symm

theorem eqMerge06Part0005 : EN.Certificate.ReplayResidualRows.Merge06Part0005.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0005.source, eqMerge05Part0010,
    eqMerge05Part0011] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 640 64 64).symm

theorem eqMerge07Part0002 : EN.Certificate.ReplayResidualRows.Merge07Part0002.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0002.source, eqMerge06Part0004,
    eqMerge06Part0005] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 128 128).symm

theorem eqMerge05Part0012 : EN.Certificate.ReplayResidualRows.Merge05Part0012.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0012.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0024,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0025] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 32 32).symm

theorem eqMerge05Part0013 : EN.Certificate.ReplayResidualRows.Merge05Part0013.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 832 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0013.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0026,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0027] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 832 32 32).symm

theorem eqMerge06Part0006 : EN.Certificate.ReplayResidualRows.Merge06Part0006.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0006.source, eqMerge05Part0012,
    eqMerge05Part0013] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 64 64).symm

theorem eqMerge05Part0014 : EN.Certificate.ReplayResidualRows.Merge05Part0014.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0014.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0028,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0029] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 32 32).symm

theorem eqMerge05Part0015 : EN.Certificate.ReplayResidualRows.Merge05Part0015.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 960 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0015.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0030,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0031] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 960 32 32).symm

theorem eqMerge06Part0007 : EN.Certificate.ReplayResidualRows.Merge06Part0007.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0007.source, eqMerge05Part0014,
    eqMerge05Part0015] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 896 64 64).symm

theorem eqMerge07Part0003 : EN.Certificate.ReplayResidualRows.Merge07Part0003.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0003.source, eqMerge06Part0006,
    eqMerge06Part0007] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 768 128 128).symm

theorem eqDegreeWindow08Part0001 :
    EN.Certificate.ReplayResidualRows.DegreeWindow08Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 512 := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow08Part0001.source,
    eqMerge07Part0002, eqMerge07Part0003] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 512 256 256).symm

theorem eqDegreeWindow09Part0000 :
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1024 := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000.source,
    eqMerge08Part0000, eqDegreeWindow08Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 512 512).symm

theorem eqMerge05Part0016 : EN.Certificate.ReplayResidualRows.Merge05Part0016.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0016.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0032,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0033] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 32 32).symm

theorem eqMerge05Part0017 : EN.Certificate.ReplayResidualRows.Merge05Part0017.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1088 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0017.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0034,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0035] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1088 32 32).symm

theorem eqMerge06Part0008 : EN.Certificate.ReplayResidualRows.Merge06Part0008.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0008.source, eqMerge05Part0016,
    eqMerge05Part0017] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 64 64).symm

theorem eqMerge05Part0018 : EN.Certificate.ReplayResidualRows.Merge05Part0018.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0018.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0036,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0037] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 32 32).symm

theorem eqMerge05Part0019 : EN.Certificate.ReplayResidualRows.Merge05Part0019.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1216 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0019.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0038,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0039] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1216 32 32).symm

theorem eqMerge06Part0009 : EN.Certificate.ReplayResidualRows.Merge06Part0009.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0009.source, eqMerge05Part0018,
    eqMerge05Part0019] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1152 64 64).symm

theorem eqMerge07Part0004 : EN.Certificate.ReplayResidualRows.Merge07Part0004.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0004.source, eqMerge06Part0008,
    eqMerge06Part0009] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 128 128).symm

theorem eqMerge05Part0020 : EN.Certificate.ReplayResidualRows.Merge05Part0020.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0020.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0040,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0041] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 32 32).symm

theorem eqMerge05Part0021 : EN.Certificate.ReplayResidualRows.Merge05Part0021.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1344 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0021.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0042,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0043] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1344 32 32).symm

theorem eqMerge06Part0010 : EN.Certificate.ReplayResidualRows.Merge06Part0010.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0010.source, eqMerge05Part0020,
    eqMerge05Part0021] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 64 64).symm

theorem eqMerge05Part0022 : EN.Certificate.ReplayResidualRows.Merge05Part0022.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0022.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0044,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0045] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 32 32).symm

theorem eqMerge05Part0023 : EN.Certificate.ReplayResidualRows.Merge05Part0023.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1472 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0023.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0046,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0047] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1472 32 32).symm

theorem eqMerge06Part0011 : EN.Certificate.ReplayResidualRows.Merge06Part0011.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0011.source, eqMerge05Part0022,
    eqMerge05Part0023] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 64 64).symm

theorem eqMerge07Part0005 : EN.Certificate.ReplayResidualRows.Merge07Part0005.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0005.source, eqMerge06Part0010,
    eqMerge06Part0011] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1280 128 128).symm

theorem eqMerge08Part0002 : EN.Certificate.ReplayResidualRows.Merge08Part0002.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 512 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002.source, eqMerge07Part0004,
    eqMerge07Part0005] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 256 256).symm

theorem eqMerge05Part0024 : EN.Certificate.ReplayResidualRows.Merge05Part0024.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0024.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0048,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0049] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 32 32).symm

theorem eqMerge05Part0025 : EN.Certificate.ReplayResidualRows.Merge05Part0025.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1600 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0025.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0050,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0051] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1600 32 32).symm

theorem eqMerge06Part0012 : EN.Certificate.ReplayResidualRows.Merge06Part0012.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0012.source, eqMerge05Part0024,
    eqMerge05Part0025] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 64 64).symm

theorem eqMerge05Part0026 : EN.Certificate.ReplayResidualRows.Merge05Part0026.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0026.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0052,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0053] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 32 32).symm

theorem eqMerge05Part0027 : EN.Certificate.ReplayResidualRows.Merge05Part0027.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1728 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0027.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0054,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0055] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1728 32 32).symm

theorem eqMerge06Part0013 : EN.Certificate.ReplayResidualRows.Merge06Part0013.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0013.source, eqMerge05Part0026,
    eqMerge05Part0027] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1664 64 64).symm

theorem eqMerge07Part0006 : EN.Certificate.ReplayResidualRows.Merge07Part0006.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 256 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0006.source, eqMerge06Part0012,
    eqMerge06Part0013] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 128 128).symm

theorem eqMerge05Part0028 : EN.Certificate.ReplayResidualRows.Merge05Part0028.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0028.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0056,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0057] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 32 32).symm

theorem eqMerge05Part0029 : EN.Certificate.ReplayResidualRows.Merge05Part0029.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1856 64 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0029.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0058,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0059] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1856 32 32).symm

theorem eqMerge06Part0014 : EN.Certificate.ReplayResidualRows.Merge06Part0014.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 128 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014.source, eqMerge05Part0028,
    eqMerge05Part0029] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 64 64).symm

theorem eqMerge05Part0030 : EN.Certificate.ReplayResidualRows.Merge05Part0030.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1920 36 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030.source,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge04Part0060,
    EN.Certificate.ReplayResidualRows.AssemblyComposedFrontier.eqMerge01Part0488] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1920 32 4).symm

theorem eqMerge07Part0007 : EN.Certificate.ReplayResidualRows.Merge07Part0007.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 164 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge07Part0007.source, eqMerge06Part0014,
    eqMerge05Part0030] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1792 128 36).symm

theorem eqMerge08Part0003 : EN.Certificate.ReplayResidualRows.Merge08Part0003.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 420 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003.source, eqMerge07Part0006,
    eqMerge07Part0007] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1536 256 164).symm

theorem eqMerge09Part0001 : EN.Certificate.ReplayResidualRows.Merge09Part0001.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 932 := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001.source, eqMerge08Part0002,
    eqMerge08Part0003] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1024 512 420).symm

theorem eqDegreeWindow10Part0000 :
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1956 := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source,
    eqDegreeWindow09Part0000, eqMerge09Part0001] using
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1024 932).symm

theorem root_eq : EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1956 :=
    eqDegreeWindow10Part0000

end EN.Certificate.ReplayResidualRows.AssemblyComposedSource
end
end
