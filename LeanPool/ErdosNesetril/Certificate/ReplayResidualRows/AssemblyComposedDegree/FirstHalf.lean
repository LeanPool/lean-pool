/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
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

/- EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore


universe u

/-- The data at page 000 of the chunked certificate array. -/
noncomputable def page000 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows00000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00240.rows.map degreeReplayTerms].flatten

theorem page000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows00000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00000.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows00016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00016.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows00032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00032.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows00048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00048.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows00064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00064.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows00080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00080.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows00096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00096.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows00112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00112.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows00128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00128.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows00144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00144.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows00160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00160.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows00176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00176.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows00192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00192.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows00208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00208.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows00224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00224.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows00240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00240.terms_zero H w D hD
  simp only [page000, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page000_support : ReplayCanonicalSupport (page000.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page000, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows00000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00240.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 001 of the chunked certificate array. -/
noncomputable def page001 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows00256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00496.rows.map degreeReplayTerms].flatten

theorem page001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows00256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00256.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows00272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00272.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows00288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00288.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows00304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00304.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows00320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00320.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows00336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00336.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows00352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00352.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows00368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00368.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows00384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00384.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows00400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00400.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows00416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00416.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows00432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00432.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows00448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00448.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows00464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00464.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows00480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00480.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows00496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00496.terms_zero H w D hD
  simp only [page001, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page001_support : ReplayCanonicalSupport (page001.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page001, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows00256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00496.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 002 of the chunked certificate array. -/
noncomputable def page002 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows00512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00752.rows.map degreeReplayTerms].flatten

theorem page002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page002.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows00512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00512.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows00528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00528.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows00544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00544.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows00560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00560.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows00576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00576.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows00592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00592.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows00608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00608.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows00624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00624.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows00640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00640.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows00656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00656.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows00672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00672.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows00688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00688.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows00704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00704.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows00720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00720.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows00736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00736.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows00752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00752.terms_zero H w D hD
  simp only [page002, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page002_support : ReplayCanonicalSupport (page002.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page002, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows00512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00752.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 003 of the chunked certificate array. -/
noncomputable def page003 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows00768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows00992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01008.rows.map degreeReplayTerms].flatten

theorem page003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page003.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows00768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00768.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows00784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00784.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows00800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00800.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows00816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00816.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows00832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00832.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows00848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00848.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows00864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00864.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows00880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00880.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows00896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00896.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows00912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00912.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows00928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00928.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows00944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00944.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows00960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00960.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows00976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00976.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows00992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows00992.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows01008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01008.terms_zero H w D hD
  simp only [page003, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page003_support : ReplayCanonicalSupport (page003.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page003, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows00768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows00992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01008.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 004 of the chunked certificate array. -/
noncomputable def page004 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows01024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01264.rows.map degreeReplayTerms].flatten

theorem page004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page004.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows01024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01024.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows01040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01040.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows01056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01056.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows01072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01072.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows01088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01088.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows01104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01104.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows01120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01120.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows01136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01136.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows01152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01152.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows01168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01168.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows01184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01184.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows01200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01200.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows01216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01216.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows01232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01232.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows01248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01248.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows01264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01264.terms_zero H w D hD
  simp only [page004, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page004_support : ReplayCanonicalSupport (page004.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page004, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows01024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01264.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 005 of the chunked certificate array. -/
noncomputable def page005 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows01280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01520.rows.map degreeReplayTerms].flatten

theorem page005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page005.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows01280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01280.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows01296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01296.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows01312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01312.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows01328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01328.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows01344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01344.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows01360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01360.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows01376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01376.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows01392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01392.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows01408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01408.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows01424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01424.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows01440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01440.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows01456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01456.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows01472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01472.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows01488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01488.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows01504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01504.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows01520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01520.terms_zero H w D hD
  simp only [page005, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page005_support : ReplayCanonicalSupport (page005.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page005, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows01280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01520.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 006 of the chunked certificate array. -/
noncomputable def page006 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows01536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01776.rows.map degreeReplayTerms].flatten

theorem page006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page006.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows01536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01536.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows01552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01552.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows01568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01568.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows01584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01584.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows01600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01600.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows01616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01616.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows01632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01632.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows01648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01648.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows01664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01664.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows01680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01680.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows01696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01696.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows01712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01712.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows01728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01728.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows01744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01744.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows01760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01760.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows01776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01776.terms_zero H w D hD
  simp only [page006, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page006_support : ReplayCanonicalSupport (page006.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page006, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows01536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01776.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 007 of the chunked certificate array. -/
noncomputable def page007 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows01792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows01984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02032.rows.map degreeReplayTerms].flatten

theorem page007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page007.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows01792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01792.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows01808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01808.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows01824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01824.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows01840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01840.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows01856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01856.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows01872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01872.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows01888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01888.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows01904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01904.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows01920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01920.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows01936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01936.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows01952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01952.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows01968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01968.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows01984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows01984.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows02000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02000.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows02016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02016.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows02032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02032.terms_zero H w D hD
  simp only [page007, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page007_support : ReplayCanonicalSupport (page007.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page007, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows01792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows01984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02032.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 008 of the chunked certificate array. -/
noncomputable def page008 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows02048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02288.rows.map degreeReplayTerms].flatten

theorem page008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page008.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows02048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02048.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows02064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02064.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows02080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02080.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows02096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02096.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows02112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02112.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows02128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02128.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows02144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02144.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows02160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02160.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows02176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02176.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows02192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02192.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows02208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02208.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows02224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02224.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows02240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02240.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows02256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02256.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows02272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02272.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows02288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02288.terms_zero H w D hD
  simp only [page008, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page008_support : ReplayCanonicalSupport (page008.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page008, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows02048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02288.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 009 of the chunked certificate array. -/
noncomputable def page009 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows02304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02544.rows.map degreeReplayTerms].flatten

theorem page009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page009.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows02304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02304.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows02320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02320.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows02336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02336.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows02352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02352.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows02368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02368.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows02384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02384.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows02400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02400.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows02416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02416.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows02432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02432.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows02448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02448.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows02464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02464.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows02480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02480.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows02496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02496.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows02512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02512.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows02528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02528.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows02544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02544.terms_zero H w D hD
  simp only [page009, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page009_support : ReplayCanonicalSupport (page009.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page009, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows02304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02544.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 010 of the chunked certificate array. -/
noncomputable def page010 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows02560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02800.rows.map degreeReplayTerms].flatten

theorem page010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page010.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows02560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02560.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows02576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02576.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows02592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02592.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows02608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02608.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows02624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02624.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows02640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02640.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows02656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02656.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows02672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02672.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows02688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02688.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows02704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02704.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows02720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02720.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows02736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02736.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows02752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02752.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows02768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02768.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows02784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02784.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows02800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02800.terms_zero H w D hD
  simp only [page010, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page010_support : ReplayCanonicalSupport (page010.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page010, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows02560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02800.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 011 of the chunked certificate array. -/
noncomputable def page011 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows02816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows02992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03056.rows.map degreeReplayTerms].flatten

theorem page011_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page011.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows02816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02816.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows02832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02832.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows02848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02848.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows02864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02864.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows02880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02880.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows02896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02896.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows02912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02912.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows02928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02928.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows02944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02944.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows02960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02960.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows02976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02976.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows02992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows02992.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows03008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03008.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows03024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03024.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows03040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03040.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows03056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03056.terms_zero H w D hD
  simp only [page011, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page011_support : ReplayCanonicalSupport (page011.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page011, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows02816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows02992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03056.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 012 of the chunked certificate array. -/
noncomputable def page012 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows03072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03312.rows.map degreeReplayTerms].flatten

theorem page012_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page012.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows03072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03072.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows03088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03088.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows03104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03104.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows03120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03120.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows03136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03136.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows03152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03152.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows03168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03168.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows03184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03184.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows03200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03200.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows03216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03216.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows03232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03232.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows03248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03248.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows03264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03264.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows03280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03280.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows03296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03296.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows03312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03312.terms_zero H w D hD
  simp only [page012, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page012_support : ReplayCanonicalSupport (page012.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page012, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows03072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03312.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 013 of the chunked certificate array. -/
noncomputable def page013 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows03328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03568.rows.map degreeReplayTerms].flatten

theorem page013_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page013.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows03328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03328.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows03344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03344.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows03360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03360.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows03376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03376.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows03392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03392.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows03408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03408.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows03424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03424.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows03440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03440.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows03456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03456.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows03472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03472.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows03488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03488.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows03504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03504.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows03520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03520.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows03536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03536.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows03552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03552.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows03568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03568.terms_zero H w D hD
  simp only [page013, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page013_support : ReplayCanonicalSupport (page013.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page013, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows03328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03568.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 014 of the chunked certificate array. -/
noncomputable def page014 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows03584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03824.rows.map degreeReplayTerms].flatten

theorem page014_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page014.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows03584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03584.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows03600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03600.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows03616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03616.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows03632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03632.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows03648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03648.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows03664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03664.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows03680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03680.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows03696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03696.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows03712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03712.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows03728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03728.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows03744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03744.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows03760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03760.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows03776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03776.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows03792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03792.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows03808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03808.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows03824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03824.terms_zero H w D hD
  simp only [page014, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page014_support : ReplayCanonicalSupport (page014.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page014, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows03584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03824.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 015 of the chunked certificate array. -/
noncomputable def page015 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows03840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows03984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04080.rows.map degreeReplayTerms].flatten

theorem page015_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page015.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows03840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03840.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows03856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03856.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows03872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03872.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows03888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03888.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows03904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03904.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows03920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03920.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows03936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03936.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows03952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03952.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows03968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03968.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows03984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows03984.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows04000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04000.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows04016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04016.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows04032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04032.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows04048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04048.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows04064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04064.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows04080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04080.terms_zero H w D hD
  simp only [page015, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page015_support : ReplayCanonicalSupport (page015.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page015, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows03840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows03984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04080.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 016 of the chunked certificate array. -/
noncomputable def page016 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows04096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04336.rows.map degreeReplayTerms].flatten

theorem page016_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page016.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows04096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04096.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows04112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04112.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows04128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04128.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows04144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04144.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows04160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04160.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows04176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04176.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows04192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04192.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows04208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04208.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows04224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04224.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows04240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04240.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows04256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04256.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows04272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04272.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows04288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04288.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows04304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04304.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows04320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04320.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows04336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04336.terms_zero H w D hD
  simp only [page016, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page016_support : ReplayCanonicalSupport (page016.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page016, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows04096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04336.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 017 of the chunked certificate array. -/
noncomputable def page017 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows04352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04592.rows.map degreeReplayTerms].flatten

theorem page017_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page017.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows04352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04352.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows04368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04368.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows04384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04384.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows04400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04400.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows04416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04416.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows04432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04432.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows04448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04448.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows04464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04464.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows04480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04480.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows04496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04496.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows04512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04512.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows04528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04528.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows04544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04544.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows04560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04560.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows04576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04576.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows04592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04592.terms_zero H w D hD
  simp only [page017, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page017_support : ReplayCanonicalSupport (page017.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page017, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows04352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04592.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 018 of the chunked certificate array. -/
noncomputable def page018 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows04608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04848.rows.map degreeReplayTerms].flatten

theorem page018_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page018.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows04608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04608.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows04624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04624.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows04640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04640.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows04656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04656.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows04672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04672.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows04688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04688.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows04704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04704.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows04720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04720.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows04736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04736.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows04752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04752.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows04768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04768.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows04784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04784.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows04800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04800.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows04816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04816.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows04832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04832.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows04848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04848.terms_zero H w D hD
  simp only [page018, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page018_support : ReplayCanonicalSupport (page018.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page018, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows04608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04848.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 019 of the chunked certificate array. -/
noncomputable def page019 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows04864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows04992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05104.rows.map degreeReplayTerms].flatten

theorem page019_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page019.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows04864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04864.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows04880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04880.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows04896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04896.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows04912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04912.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows04928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04928.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows04944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04944.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows04960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04960.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows04976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04976.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows04992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows04992.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows05008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05008.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows05024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05024.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows05040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05040.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows05056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05056.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows05072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05072.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows05088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05088.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows05104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05104.terms_zero H w D hD
  simp only [page019, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page019_support : ReplayCanonicalSupport (page019.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page019, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows04864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows04992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05104.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 020 of the chunked certificate array. -/
noncomputable def page020 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows05120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05360.rows.map degreeReplayTerms].flatten

theorem page020_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page020.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows05120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05120.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows05136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05136.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows05152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05152.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows05168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05168.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows05184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05184.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows05200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05200.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows05216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05216.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows05232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05232.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows05248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05248.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows05264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05264.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows05280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05280.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows05296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05296.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows05312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05312.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows05328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05328.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows05344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05344.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows05360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05360.terms_zero H w D hD
  simp only [page020, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page020_support : ReplayCanonicalSupport (page020.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page020, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows05120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05360.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 021 of the chunked certificate array. -/
noncomputable def page021 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows05376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05616.rows.map degreeReplayTerms].flatten

theorem page021_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page021.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows05376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05376.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows05392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05392.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows05408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05408.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows05424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05424.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows05440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05440.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows05456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05456.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows05472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05472.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows05488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05488.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows05504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05504.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows05520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05520.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows05536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05536.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows05552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05552.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows05568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05568.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows05584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05584.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows05600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05600.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows05616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05616.terms_zero H w D hD
  simp only [page021, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page021_support : ReplayCanonicalSupport (page021.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page021, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows05376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05616.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 022 of the chunked certificate array. -/
noncomputable def page022 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows05632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05872.rows.map degreeReplayTerms].flatten

theorem page022_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page022.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows05632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05632.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows05648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05648.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows05664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05664.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows05680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05680.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows05696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05696.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows05712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05712.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows05728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05728.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows05744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05744.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows05760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05760.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows05776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05776.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows05792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05792.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows05808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05808.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows05824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05824.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows05840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05840.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows05856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05856.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows05872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05872.terms_zero H w D hD
  simp only [page022, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page022_support : ReplayCanonicalSupport (page022.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page022, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows05632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05872.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 023 of the chunked certificate array. -/
noncomputable def page023 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows05888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows05984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06128.rows.map degreeReplayTerms].flatten

theorem page023_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page023.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows05888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05888.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows05904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05904.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows05920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05920.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows05936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05936.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows05952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05952.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows05968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05968.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows05984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows05984.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows06000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06000.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows06016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06016.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows06032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06032.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows06048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06048.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows06064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06064.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows06080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06080.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows06096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06096.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows06112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06112.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows06128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06128.terms_zero H w D hD
  simp only [page023, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page023_support : ReplayCanonicalSupport (page023.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page023, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows05888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows05984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06128.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 024 of the chunked certificate array. -/
noncomputable def page024 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows06144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06384.rows.map degreeReplayTerms].flatten

theorem page024_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page024.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows06144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06144.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows06160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06160.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows06176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06176.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows06192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06192.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows06208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06208.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows06224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06224.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows06240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06240.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows06256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06256.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows06272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06272.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows06288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06288.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows06304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06304.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows06320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06320.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows06336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06336.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows06352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06352.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows06368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06368.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows06384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06384.terms_zero H w D hD
  simp only [page024, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page024_support : ReplayCanonicalSupport (page024.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page024, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows06144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06384.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 025 of the chunked certificate array. -/
noncomputable def page025 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows06400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06640.rows.map degreeReplayTerms].flatten

theorem page025_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page025.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows06400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06400.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows06416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06416.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows06432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06432.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows06448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06448.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows06464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06464.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows06480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06480.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows06496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06496.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows06512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06512.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows06528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06528.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows06544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06544.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows06560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06560.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows06576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06576.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows06592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06592.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows06608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06608.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows06624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06624.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows06640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06640.terms_zero H w D hD
  simp only [page025, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page025_support : ReplayCanonicalSupport (page025.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page025, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows06400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06640.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 026 of the chunked certificate array. -/
noncomputable def page026 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows06656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06896.rows.map degreeReplayTerms].flatten

theorem page026_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page026.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows06656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06656.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows06672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06672.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows06688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06688.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows06704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06704.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows06720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06720.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows06736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06736.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows06752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06752.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows06768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06768.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows06784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06784.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows06800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06800.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows06816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06816.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows06832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06832.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows06848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06848.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows06864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06864.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows06880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06880.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows06896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06896.terms_zero H w D hD
  simp only [page026, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page026_support : ReplayCanonicalSupport (page026.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page026, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows06656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06896.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 027 of the chunked certificate array. -/
noncomputable def page027 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows06912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows06992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07152.rows.map degreeReplayTerms].flatten

theorem page027_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page027.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows06912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06912.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows06928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06928.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows06944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06944.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows06960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06960.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows06976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06976.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows06992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows06992.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows07008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07008.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows07024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07024.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows07040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07040.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows07056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07056.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows07072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07072.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows07088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07088.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows07104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07104.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows07120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07120.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows07136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07136.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows07152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07152.terms_zero H w D hD
  simp only [page027, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page027_support : ReplayCanonicalSupport (page027.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page027, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows06912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows06992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07152.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 028 of the chunked certificate array. -/
noncomputable def page028 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows07168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07408.rows.map degreeReplayTerms].flatten

theorem page028_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page028.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows07168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07168.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows07184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07184.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows07200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07200.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows07216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07216.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows07232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07232.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows07248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07248.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows07264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07264.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows07280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07280.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows07296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07296.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows07312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07312.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows07328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07328.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows07344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07344.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows07360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07360.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows07376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07376.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows07392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07392.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows07408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07408.terms_zero H w D hD
  simp only [page028, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page028_support : ReplayCanonicalSupport (page028.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page028, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows07168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07408.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 029 of the chunked certificate array. -/
noncomputable def page029 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows07424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07664.rows.map degreeReplayTerms].flatten

theorem page029_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page029.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows07424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07424.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows07440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07440.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows07456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07456.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows07472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07472.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows07488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07488.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows07504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07504.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows07520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07520.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows07536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07536.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows07552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07552.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows07568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07568.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows07584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07584.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows07600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07600.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows07616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07616.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows07632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07632.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows07648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07648.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows07664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07664.terms_zero H w D hD
  simp only [page029, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page029_support : ReplayCanonicalSupport (page029.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page029, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows07424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07664.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 030 of the chunked certificate array. -/
noncomputable def page030 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows07680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07920.rows.map degreeReplayTerms].flatten

theorem page030_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page030.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows07680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07680.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows07696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07696.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows07712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07712.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows07728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07728.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows07744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07744.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows07760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07760.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows07776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07776.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows07792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07792.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows07808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07808.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows07824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07824.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows07840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07840.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows07856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07856.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows07872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07872.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows07888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07888.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows07904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07904.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows07920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07920.terms_zero H w D hD
  simp only [page030, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page030_support : ReplayCanonicalSupport (page030.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page030, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows07680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07920.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 031 of the chunked certificate array. -/
noncomputable def page031 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows07936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows07984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08176.rows.map degreeReplayTerms].flatten

theorem page031_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page031.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows07936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07936.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows07952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07952.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows07968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07968.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows07984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows07984.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows08000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08000.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows08016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08016.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows08032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08032.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows08048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08048.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows08064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08064.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows08080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08080.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows08096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08096.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows08112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08112.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows08128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08128.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows08144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08144.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows08160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08160.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows08176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08176.terms_zero H w D hD
  simp only [page031, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page031_support : ReplayCanonicalSupport (page031.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page031, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows07936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows07984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08176.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 032 of the chunked certificate array. -/
noncomputable def page032 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows08192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08432.rows.map degreeReplayTerms].flatten

theorem page032_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page032.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows08192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08192.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows08208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08208.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows08224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08224.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows08240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08240.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows08256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08256.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows08272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08272.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows08288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08288.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows08304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08304.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows08320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08320.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows08336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08336.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows08352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08352.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows08368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08368.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows08384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08384.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows08400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08400.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows08416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08416.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows08432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08432.terms_zero H w D hD
  simp only [page032, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page032_support : ReplayCanonicalSupport (page032.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page032, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows08192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08432.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 033 of the chunked certificate array. -/
noncomputable def page033 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows08448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08688.rows.map degreeReplayTerms].flatten

theorem page033_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page033.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows08448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08448.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows08464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08464.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows08480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08480.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows08496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08496.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows08512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08512.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows08528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08528.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows08544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08544.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows08560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08560.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows08576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08576.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows08592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08592.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows08608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08608.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows08624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08624.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows08640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08640.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows08656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08656.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows08672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08672.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows08688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08688.terms_zero H w D hD
  simp only [page033, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page033_support : ReplayCanonicalSupport (page033.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page033, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows08448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08688.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 034 of the chunked certificate array. -/
noncomputable def page034 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows08704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08944.rows.map degreeReplayTerms].flatten

theorem page034_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page034.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows08704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08704.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows08720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08720.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows08736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08736.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows08752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08752.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows08768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08768.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows08784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08784.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows08800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08800.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows08816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08816.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows08832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08832.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows08848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08848.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows08864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08864.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows08880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08880.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows08896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08896.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows08912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08912.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows08928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08928.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows08944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08944.terms_zero H w D hD
  simp only [page034, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page034_support : ReplayCanonicalSupport (page034.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page034, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows08704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08944.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 035 of the chunked certificate array. -/
noncomputable def page035 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows08960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows08992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09200.rows.map degreeReplayTerms].flatten

theorem page035_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page035.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows08960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08960.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows08976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08976.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows08992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows08992.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows09008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09008.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows09024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09024.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows09040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09040.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows09056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09056.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows09072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09072.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows09088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09088.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows09104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09104.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows09120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09120.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows09136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09136.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows09152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09152.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows09168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09168.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows09184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09184.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows09200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09200.terms_zero H w D hD
  simp only [page035, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page035_support : ReplayCanonicalSupport (page035.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page035, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows08960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows08992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09200.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 036 of the chunked certificate array. -/
noncomputable def page036 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows09216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09456.rows.map degreeReplayTerms].flatten

theorem page036_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page036.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows09216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09216.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows09232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09232.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows09248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09248.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows09264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09264.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows09280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09280.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows09296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09296.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows09312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09312.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows09328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09328.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows09344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09344.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows09360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09360.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows09376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09376.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows09392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09392.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows09408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09408.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows09424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09424.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows09440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09440.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows09456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09456.terms_zero H w D hD
  simp only [page036, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page036_support : ReplayCanonicalSupport (page036.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page036, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows09216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09456.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 037 of the chunked certificate array. -/
noncomputable def page037 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows09472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09712.rows.map degreeReplayTerms].flatten

theorem page037_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page037.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows09472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09472.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows09488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09488.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows09504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09504.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows09520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09520.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows09536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09536.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows09552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09552.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows09568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09568.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows09584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09584.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows09600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09600.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows09616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09616.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows09632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09632.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows09648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09648.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows09664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09664.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows09680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09680.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows09696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09696.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows09712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09712.terms_zero H w D hD
  simp only [page037, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page037_support : ReplayCanonicalSupport (page037.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page037, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows09472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09712.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 038 of the chunked certificate array. -/
noncomputable def page038 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows09728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows09968.rows.map degreeReplayTerms].flatten

theorem page038_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page038.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows09728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09728.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows09744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09744.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows09760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09760.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows09776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09776.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows09792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09792.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows09808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09808.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows09824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09824.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows09840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09840.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows09856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09856.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows09872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09872.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows09888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09888.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows09904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09904.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows09920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09920.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows09936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09936.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows09952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09952.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows09968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09968.terms_zero H w D hD
  simp only [page038, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page038_support : ReplayCanonicalSupport (page038.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page038, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows09728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows09968.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 039 of the chunked certificate array. -/
noncomputable def page039 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows09984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10224.rows.map degreeReplayTerms].flatten

theorem page039_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page039.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows09984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows09984.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows10000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10000.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows10016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10016.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows10032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10032.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows10048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10048.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows10064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10064.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows10080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10080.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows10096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10096.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows10112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10112.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows10128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10128.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows10144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10144.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows10160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10160.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows10176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10176.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows10192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10192.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows10208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10208.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows10224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10224.terms_zero H w D hD
  simp only [page039, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page039_support : ReplayCanonicalSupport (page039.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page039, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows09984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10224.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 040 of the chunked certificate array. -/
noncomputable def page040 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows10240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10480.rows.map degreeReplayTerms].flatten

theorem page040_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page040.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows10240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10240.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows10256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10256.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows10272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10272.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows10288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10288.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows10304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10304.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows10320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10320.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows10336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10336.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows10352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10352.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows10368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10368.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows10384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10384.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows10400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10400.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows10416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10416.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows10432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10432.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows10448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10448.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows10464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10464.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows10480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10480.terms_zero H w D hD
  simp only [page040, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page040_support : ReplayCanonicalSupport (page040.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page040, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows10240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10480.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 041 of the chunked certificate array. -/
noncomputable def page041 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows10496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10736.rows.map degreeReplayTerms].flatten

theorem page041_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page041.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows10496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10496.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows10512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10512.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows10528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10528.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows10544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10544.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows10560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10560.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows10576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10576.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows10592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10592.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows10608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10608.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows10624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10624.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows10640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10640.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows10656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10656.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows10672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10672.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows10688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10688.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows10704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10704.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows10720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10720.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows10736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10736.terms_zero H w D hD
  simp only [page041, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page041_support : ReplayCanonicalSupport (page041.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page041, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows10496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10736.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 042 of the chunked certificate array. -/
noncomputable def page042 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows10752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows10992.rows.map degreeReplayTerms].flatten

theorem page042_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page042.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows10752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10752.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows10768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10768.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows10784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10784.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows10800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10800.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows10816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10816.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows10832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10832.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows10848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10848.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows10864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10864.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows10880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10880.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows10896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10896.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows10912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10912.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows10928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10928.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows10944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10944.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows10960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10960.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows10976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10976.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows10992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows10992.terms_zero H w D hD
  simp only [page042, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page042_support : ReplayCanonicalSupport (page042.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page042, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows10752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows10992.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 043 of the chunked certificate array. -/
noncomputable def page043 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows11008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11248.rows.map degreeReplayTerms].flatten

theorem page043_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page043.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows11008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11008.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows11024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11024.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows11040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11040.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows11056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11056.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows11072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11072.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows11088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11088.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows11104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11104.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows11120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11120.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows11136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11136.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows11152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11152.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows11168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11168.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows11184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11184.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows11200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11200.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows11216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11216.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows11232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11232.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows11248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11248.terms_zero H w D hD
  simp only [page043, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page043_support : ReplayCanonicalSupport (page043.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page043, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows11008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11248.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 044 of the chunked certificate array. -/
noncomputable def page044 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows11264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11504.rows.map degreeReplayTerms].flatten

theorem page044_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page044.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows11264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11264.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows11280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11280.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows11296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11296.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows11312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11312.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows11328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11328.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows11344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11344.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows11360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11360.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows11376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11376.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows11392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11392.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows11408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11408.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows11424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11424.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows11440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11440.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows11456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11456.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows11472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11472.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows11488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11488.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows11504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11504.terms_zero H w D hD
  simp only [page044, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page044_support : ReplayCanonicalSupport (page044.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page044, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows11264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11504.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 045 of the chunked certificate array. -/
noncomputable def page045 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows11520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11760.rows.map degreeReplayTerms].flatten

theorem page045_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page045.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows11520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11520.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows11536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11536.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows11552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11552.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows11568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11568.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows11584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11584.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows11600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11600.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows11616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11616.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows11632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11632.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows11648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11648.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows11664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11664.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows11680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11680.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows11696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11696.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows11712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11712.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows11728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11728.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows11744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11744.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows11760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11760.terms_zero H w D hD
  simp only [page045, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page045_support : ReplayCanonicalSupport (page045.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page045, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows11520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11760.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 046 of the chunked certificate array. -/
noncomputable def page046 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows11776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows11984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12016.rows.map degreeReplayTerms].flatten

theorem page046_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page046.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows11776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11776.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows11792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11792.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows11808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11808.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows11824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11824.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows11840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11840.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows11856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11856.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows11872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11872.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows11888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11888.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows11904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11904.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows11920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11920.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows11936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11936.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows11952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11952.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows11968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11968.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows11984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows11984.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows12000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12000.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows12016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12016.terms_zero H w D hD
  simp only [page046, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page046_support : ReplayCanonicalSupport (page046.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page046, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows11776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows11984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12016.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 047 of the chunked certificate array. -/
noncomputable def page047 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows12032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12272.rows.map degreeReplayTerms].flatten

theorem page047_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page047.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows12032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12032.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows12048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12048.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows12064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12064.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows12080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12080.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows12096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12096.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows12112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12112.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows12128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12128.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows12144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12144.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows12160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12160.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows12176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12176.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows12192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12192.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows12208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12208.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows12224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12224.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows12240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12240.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows12256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12256.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows12272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12272.terms_zero H w D hD
  simp only [page047, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page047_support : ReplayCanonicalSupport (page047.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page047, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows12032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12272.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 048 of the chunked certificate array. -/
noncomputable def page048 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows12288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12528.rows.map degreeReplayTerms].flatten

theorem page048_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page048.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows12288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12288.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows12304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12304.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows12320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12320.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows12336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12336.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows12352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12352.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows12368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12368.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows12384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12384.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows12400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12400.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows12416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12416.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows12432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12432.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows12448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12448.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows12464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12464.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows12480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12480.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows12496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12496.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows12512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12512.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows12528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12528.terms_zero H w D hD
  simp only [page048, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page048_support : ReplayCanonicalSupport (page048.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page048, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows12288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12528.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 049 of the chunked certificate array. -/
noncomputable def page049 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows12544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12784.rows.map degreeReplayTerms].flatten

theorem page049_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page049.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows12544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12544.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows12560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12560.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows12576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12576.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows12592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12592.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows12608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12608.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows12624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12624.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows12640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12640.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows12656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12656.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows12672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12672.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows12688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12688.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows12704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12704.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows12720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12720.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows12736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12736.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows12752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12752.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows12768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12768.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows12784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12784.terms_zero H w D hD
  simp only [page049, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page049_support : ReplayCanonicalSupport (page049.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page049, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows12544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12784.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 050 of the chunked certificate array. -/
noncomputable def page050 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows12800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows12992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13040.rows.map degreeReplayTerms].flatten

theorem page050_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page050.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows12800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12800.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows12816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12816.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows12832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12832.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows12848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12848.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows12864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12864.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows12880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12880.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows12896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12896.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows12912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12912.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows12928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12928.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows12944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12944.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows12960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12960.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows12976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12976.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows12992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows12992.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows13008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13008.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows13024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13024.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows13040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13040.terms_zero H w D hD
  simp only [page050, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page050_support : ReplayCanonicalSupport (page050.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page050, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows12800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows12992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13040.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 051 of the chunked certificate array. -/
noncomputable def page051 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows13056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13296.rows.map degreeReplayTerms].flatten

theorem page051_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page051.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows13056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13056.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows13072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13072.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows13088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13088.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows13104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13104.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows13120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13120.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows13136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13136.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows13152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13152.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows13168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13168.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows13184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13184.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows13200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13200.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows13216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13216.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows13232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13232.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows13248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13248.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows13264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13264.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows13280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13280.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows13296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13296.terms_zero H w D hD
  simp only [page051, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page051_support : ReplayCanonicalSupport (page051.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page051, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows13056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13296.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 052 of the chunked certificate array. -/
noncomputable def page052 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows13312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13552.rows.map degreeReplayTerms].flatten

theorem page052_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page052.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows13312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13312.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows13328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13328.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows13344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13344.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows13360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13360.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows13376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13376.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows13392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13392.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows13408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13408.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows13424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13424.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows13440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13440.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows13456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13456.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows13472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13472.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows13488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13488.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows13504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13504.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows13520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13520.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows13536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13536.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows13552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13552.terms_zero H w D hD
  simp only [page052, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page052_support : ReplayCanonicalSupport (page052.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page052, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows13312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13552.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 053 of the chunked certificate array. -/
noncomputable def page053 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows13568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13808.rows.map degreeReplayTerms].flatten

theorem page053_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page053.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows13568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13568.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows13584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13584.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows13600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13600.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows13616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13616.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows13632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13632.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows13648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13648.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows13664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13664.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows13680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13680.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows13696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13696.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows13712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13712.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows13728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13728.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows13744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13744.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows13760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13760.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows13776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13776.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows13792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13792.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows13808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13808.terms_zero H w D hD
  simp only [page053, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page053_support : ReplayCanonicalSupport (page053.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page053, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows13568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13808.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 054 of the chunked certificate array. -/
noncomputable def page054 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows13824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows13984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14064.rows.map degreeReplayTerms].flatten

theorem page054_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page054.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows13824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13824.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows13840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13840.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows13856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13856.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows13872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13872.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows13888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13888.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows13904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13904.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows13920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13920.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows13936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13936.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows13952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13952.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows13968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13968.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows13984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows13984.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows14000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14000.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows14016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14016.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows14032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14032.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows14048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14048.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows14064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14064.terms_zero H w D hD
  simp only [page054, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page054_support : ReplayCanonicalSupport (page054.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page054, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows13824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows13984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14064.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 055 of the chunked certificate array. -/
noncomputable def page055 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows14080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14320.rows.map degreeReplayTerms].flatten

theorem page055_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page055.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows14080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14080.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows14096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14096.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows14112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14112.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows14128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14128.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows14144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14144.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows14160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14160.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows14176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14176.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows14192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14192.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows14208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14208.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows14224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14224.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows14240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14240.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows14256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14256.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows14272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14272.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows14288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14288.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows14304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14304.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows14320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14320.terms_zero H w D hD
  simp only [page055, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page055_support : ReplayCanonicalSupport (page055.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page055, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows14080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14320.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 056 of the chunked certificate array. -/
noncomputable def page056 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows14336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14368.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14576.rows.map degreeReplayTerms].flatten

theorem page056_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page056.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows14336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14336.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows14352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14352.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows14368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14368.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows14384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14384.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows14400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14400.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows14416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14416.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows14432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14432.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows14448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14448.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows14464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14464.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows14480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14480.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows14496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14496.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows14512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14512.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows14528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14528.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows14544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14544.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows14560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14560.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows14576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14576.terms_zero H w D hD
  simp only [page056, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page056_support : ReplayCanonicalSupport (page056.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page056, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows14336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14368.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14576.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 057 of the chunked certificate array. -/
noncomputable def page057 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows14592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14624.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14832.rows.map degreeReplayTerms].flatten

theorem page057_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page057.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows14592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14592.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows14608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14608.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows14624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14624.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows14640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14640.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows14656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14656.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows14672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14672.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows14688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14688.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows14704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14704.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows14720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14720.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows14736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14736.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows14752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14752.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows14768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14768.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows14784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14784.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows14800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14800.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows14816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14816.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows14832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14832.terms_zero H w D hD
  simp only [page057, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page057_support : ReplayCanonicalSupport (page057.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page057, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows14592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14624.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14832.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 058 of the chunked certificate array. -/
noncomputable def page058 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows14848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14880.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows14992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15088.rows.map degreeReplayTerms].flatten

theorem page058_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page058.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows14848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14848.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows14864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14864.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows14880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14880.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows14896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14896.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows14912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14912.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows14928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14928.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows14944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14944.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows14960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14960.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows14976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14976.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows14992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows14992.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows15008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15008.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows15024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15024.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows15040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15040.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows15056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15056.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows15072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15072.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows15088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15088.terms_zero H w D hD
  simp only [page058, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page058_support : ReplayCanonicalSupport (page058.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page058, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows14848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14880.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows14992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15088.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 059 of the chunked certificate array. -/
noncomputable def page059 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows15104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15136.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15344.rows.map degreeReplayTerms].flatten

theorem page059_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page059.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows15104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15104.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows15120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15120.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows15136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15136.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows15152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15152.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows15168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15168.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows15184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15184.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows15200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15200.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows15216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15216.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows15232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15232.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows15248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15248.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows15264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15264.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows15280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15280.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows15296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15296.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows15312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15312.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows15328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15328.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows15344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15344.terms_zero H w D hD
  simp only [page059, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page059_support : ReplayCanonicalSupport (page059.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page059, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows15104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15136.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15344.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 060 of the chunked certificate array. -/
noncomputable def page060 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows15360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15392.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15600.rows.map degreeReplayTerms].flatten

theorem page060_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page060.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows15360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15360.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows15376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15376.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows15392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15392.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows15408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15408.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows15424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15424.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows15440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15440.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows15456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15456.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows15472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15472.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows15488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15488.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows15504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15504.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows15520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15520.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows15536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15536.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows15552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15552.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows15568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15568.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows15584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15584.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows15600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15600.terms_zero H w D hD
  simp only [page060, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page060_support : ReplayCanonicalSupport (page060.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page060, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows15360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15392.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15600.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 061 of the chunked certificate array. -/
noncomputable def page061 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows15616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15648.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15856.rows.map degreeReplayTerms].flatten

theorem page061_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page061.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows15616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15616.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows15632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15632.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows15648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15648.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows15664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15664.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows15680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15680.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows15696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15696.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows15712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15712.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows15728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15728.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows15744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15744.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows15760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15760.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows15776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15776.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows15792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15792.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows15808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15808.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows15824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15824.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows15840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15840.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows15856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15856.terms_zero H w D hD
  simp only [page061, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page061_support : ReplayCanonicalSupport (page061.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page061, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows15616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15648.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15856.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 062 of the chunked certificate array. -/
noncomputable def page062 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows15872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15904.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows15984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16112.rows.map degreeReplayTerms].flatten

theorem page062_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page062.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows15872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15872.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows15888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15888.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows15904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15904.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows15920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15920.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows15936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15936.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows15952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15952.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows15968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15968.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows15984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows15984.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows16000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16000.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows16016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16016.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows16032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16032.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows16048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16048.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows16064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16064.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows16080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16080.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows16096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16096.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows16112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16112.terms_zero H w D hD
  simp only [page062, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page062_support : ReplayCanonicalSupport (page062.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page062, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows15872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15904.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows15984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16112.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 063 of the chunked certificate array. -/
noncomputable def page063 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows16128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16160.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16224.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16240.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16256.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16272.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16288.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16304.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16320.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16336.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16352.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16368.rows.map degreeReplayTerms].flatten

theorem page063_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page063.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows16128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16128.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows16144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16144.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows16160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16160.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows16176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16176.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows16192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16192.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows16208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16208.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows16224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16224.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows16240.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16240.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows16256.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16256.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows16272.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16272.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows16288.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16288.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows16304.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16304.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows16320.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16320.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows16336.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16336.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows16352.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16352.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows16368.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16368.terms_zero H w D hD
  simp only [page063, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page063_support : ReplayCanonicalSupport (page063.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page063, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows16128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16240.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16256.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16352.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16368.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 064 of the chunked certificate array. -/
noncomputable def page064 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows16384.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16400.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16416.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16432.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16448.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16464.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16480.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16496.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16512.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16528.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16544.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16560.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16576.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16592.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16608.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16624.rows.map degreeReplayTerms].flatten

theorem page064_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page064.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows16384.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16384.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows16400.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16400.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows16416.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16416.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows16432.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16432.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows16448.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16448.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows16464.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16464.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows16480.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16480.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows16496.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16496.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows16512.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16512.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows16528.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16528.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows16544.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16544.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows16560.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16560.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows16576.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16576.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows16592.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16592.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows16608.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16608.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows16624.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16624.terms_zero H w D hD
  simp only [page064, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page064_support : ReplayCanonicalSupport (page064.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page064, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows16384.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16400.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16416.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16432.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16448.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16464.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16480.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16496.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16512.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16528.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16544.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16560.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16576.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16592.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16608.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16624.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 065 of the chunked certificate array. -/
noncomputable def page065 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows16640.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16656.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16672.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16688.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16704.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16720.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16736.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16752.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16768.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16784.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16800.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16816.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16832.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16848.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16864.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16880.rows.map degreeReplayTerms].flatten

theorem page065_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page065.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows16640.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16640.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows16656.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16656.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows16672.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16672.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows16688.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16688.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows16704.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16704.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows16720.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16720.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows16736.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16736.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows16752.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16752.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows16768.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16768.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows16784.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16784.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows16800.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16800.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows16816.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16816.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows16832.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16832.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows16848.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16848.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows16864.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16864.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows16880.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16880.terms_zero H w D hD
  simp only [page065, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page065_support : ReplayCanonicalSupport (page065.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page065, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows16640.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16656.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16672.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16688.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16704.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16720.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16736.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16752.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16768.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16784.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16800.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16816.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16832.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16848.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16864.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16880.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 066 of the chunked certificate array. -/
noncomputable def page066 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows16896.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16912.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16928.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16944.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16960.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16976.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows16992.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17008.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17024.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17040.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17056.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17072.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17088.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17104.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17120.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17136.rows.map degreeReplayTerms].flatten

theorem page066_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page066.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows16896.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16896.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows16912.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16912.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows16928.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16928.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows16944.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16944.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows16960.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16960.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows16976.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16976.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows16992.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows16992.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows17008.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17008.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows17024.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17024.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows17040.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17040.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows17056.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17056.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows17072.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17072.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows17088.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17088.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows17104.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17104.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows17120.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17120.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows17136.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17136.terms_zero H w D hD
  simp only [page066, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page066_support : ReplayCanonicalSupport (page066.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page066, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows16896.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16912.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16928.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16944.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16960.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16976.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows16992.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17008.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17120.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17136.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 067 of the chunked certificate array. -/
noncomputable def page067 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows17152.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17168.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17184.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17200.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17216.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17232.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17248.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17264.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17280.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17296.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17312.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17328.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17344.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17360.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17376.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17392.rows.map degreeReplayTerms].flatten

theorem page067_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page067.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows17152.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17152.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows17168.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17168.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows17184.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17184.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows17200.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17200.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows17216.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17216.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows17232.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17232.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows17248.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17248.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows17264.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17264.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows17280.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17280.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows17296.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17296.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows17312.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17312.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows17328.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17328.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows17344.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17344.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows17360.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17360.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows17376.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17376.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows17392.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17392.terms_zero H w D hD
  simp only [page067, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page067_support : ReplayCanonicalSupport (page067.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page067, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows17152.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17168.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17184.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17200.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17248.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17264.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17280.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17360.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17376.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17392.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 068 of the chunked certificate array. -/
noncomputable def page068 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows17408.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17424.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17440.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17456.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17472.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17488.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17504.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17520.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17536.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17552.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17568.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17584.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17600.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17616.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17632.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17648.rows.map degreeReplayTerms].flatten

theorem page068_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page068.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows17408.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17408.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows17424.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17424.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows17440.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17440.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows17456.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17456.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows17472.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17472.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows17488.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17488.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows17504.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17504.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows17520.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17520.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows17536.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17536.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows17552.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17552.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows17568.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17568.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows17584.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17584.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows17600.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17600.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows17616.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17616.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows17632.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17632.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows17648.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17648.terms_zero H w D hD
  simp only [page068, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page068_support : ReplayCanonicalSupport (page068.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page068, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows17408.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17424.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17440.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17456.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17472.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17488.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17504.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17520.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17536.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17552.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17568.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17584.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17600.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17616.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17632.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17648.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 069 of the chunked certificate array. -/
noncomputable def page069 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows17664.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17680.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17696.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17712.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17728.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17744.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17760.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17776.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17792.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17808.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17824.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17840.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17856.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17872.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17888.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17904.rows.map degreeReplayTerms].flatten

theorem page069_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page069.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows17664.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17664.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows17680.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17680.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows17696.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17696.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows17712.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17712.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows17728.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17728.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows17744.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17744.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows17760.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17760.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows17776.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17776.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows17792.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17792.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows17808.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17808.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows17824.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17824.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows17840.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17840.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows17856.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17856.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows17872.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17872.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows17888.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17888.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows17904.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17904.terms_zero H w D hD
  simp only [page069, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page069_support : ReplayCanonicalSupport (page069.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page069, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows17664.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17680.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17696.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17712.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17728.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17744.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17760.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17776.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17792.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17808.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17824.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17840.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17856.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17872.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17888.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17904.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 070 of the chunked certificate array. -/
noncomputable def page070 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows17920.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17936.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17952.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17968.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows17984.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18000.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18016.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18032.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18048.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18064.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18080.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18096.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18112.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18128.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18144.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18160.rows.map degreeReplayTerms].flatten

theorem page070_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page070.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows17920.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17920.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows17936.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17936.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows17952.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17952.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows17968.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17968.terms_zero H w D hD
  have h4 : ((EN.Certificate.ReplayDegreeRows.Rows17984.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows17984.terms_zero H w D hD
  have h5 : ((EN.Certificate.ReplayDegreeRows.Rows18000.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18000.terms_zero H w D hD
  have h6 : ((EN.Certificate.ReplayDegreeRows.Rows18016.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18016.terms_zero H w D hD
  have h7 : ((EN.Certificate.ReplayDegreeRows.Rows18032.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18032.terms_zero H w D hD
  have h8 : ((EN.Certificate.ReplayDegreeRows.Rows18048.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18048.terms_zero H w D hD
  have h9 : ((EN.Certificate.ReplayDegreeRows.Rows18064.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18064.terms_zero H w D hD
  have h10 : ((EN.Certificate.ReplayDegreeRows.Rows18080.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18080.terms_zero H w D hD
  have h11 : ((EN.Certificate.ReplayDegreeRows.Rows18096.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18096.terms_zero H w D hD
  have h12 : ((EN.Certificate.ReplayDegreeRows.Rows18112.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18112.terms_zero H w D hD
  have h13 : ((EN.Certificate.ReplayDegreeRows.Rows18128.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18128.terms_zero H w D hD
  have h14 : ((EN.Certificate.ReplayDegreeRows.Rows18144.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18144.terms_zero H w D hD
  have h15 : ((EN.Certificate.ReplayDegreeRows.Rows18160.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18160.terms_zero H w D hD
  simp only [page070, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem page070_support : ReplayCanonicalSupport (page070.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page070, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows17920.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17936.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17952.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17968.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows17984.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18000.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18048.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18064.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18080.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18112.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18128.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18144.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18160.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

/-- The data at page 071 of the chunked certificate array. -/
noncomputable def page071 : List (ℚ × ReplayTerms) := [
  EN.Certificate.ReplayDegreeRows.Rows18176.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18192.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18208.rows.map degreeReplayTerms,
  EN.Certificate.ReplayDegreeRows.Rows18224.rows.map degreeReplayTerms].flatten

theorem page071_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (page071.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w
      D)).sum = 0 := by
  have h0 : ((EN.Certificate.ReplayDegreeRows.Rows18176.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18176.terms_zero H w D hD
  have h1 : ((EN.Certificate.ReplayDegreeRows.Rows18192.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18192.terms_zero H w D hD
  have h2 : ((EN.Certificate.ReplayDegreeRows.Rows18208.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18208.terms_zero H w D hD
  have h3 : ((EN.Certificate.ReplayDegreeRows.Rows18224.rows.map degreeReplayTerms).map
    (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum = 0 :=
    EN.Certificate.ReplayDegreeRows.Rows18224.terms_zero H w D hD
  simp only [page071, List.flatten_cons, List.flatten_nil,
    List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
    h0, h1, h2, h3]

theorem page071_support : ReplayCanonicalSupport (page071.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page071, List.flatten_cons, List.flatten_nil, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.DegreeRows18176.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18208.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.DegreeRows18224.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- Page 000 of the coefficient contribution for group 00. -/
noncomputable def group00Part000 : List (ℚ × ReplayTerms) := page000 ++ page001

theorem group00Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part000, List.map_append, List.sum_append, page000_eval H w D hD,
    page001_eval H w D hD, add_zero]

theorem group00Part000_support : ReplayCanonicalSupport (group00Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part000, List.flatMap_append]
  exact page000_support.append page001_support

/-- Page 001 of the coefficient contribution for group 00. -/
noncomputable def group00Part001 : List (ℚ × ReplayTerms) := page002 ++ page003

theorem group00Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part001, List.map_append, List.sum_append, page002_eval H w D hD,
    page003_eval H w D hD, add_zero]

theorem group00Part001_support : ReplayCanonicalSupport (group00Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part001, List.flatMap_append]
  exact page002_support.append page003_support

/-- Page 002 of the coefficient contribution for group 00. -/
noncomputable def group00Part002 : List (ℚ × ReplayTerms) := page004 ++ page005

theorem group00Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part002.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part002, List.map_append, List.sum_append, page004_eval H w D hD,
    page005_eval H w D hD, add_zero]

theorem group00Part002_support : ReplayCanonicalSupport (group00Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part002, List.flatMap_append]
  exact page004_support.append page005_support

/-- Page 003 of the coefficient contribution for group 00. -/
noncomputable def group00Part003 : List (ℚ × ReplayTerms) := page006 ++ page007

theorem group00Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part003.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part003, List.map_append, List.sum_append, page006_eval H w D hD,
    page007_eval H w D hD, add_zero]

theorem group00Part003_support : ReplayCanonicalSupport (group00Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part003, List.flatMap_append]
  exact page006_support.append page007_support

/-- Page 004 of the coefficient contribution for group 00. -/
noncomputable def group00Part004 : List (ℚ × ReplayTerms) := page008 ++ page009

theorem group00Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part004.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part004, List.map_append, List.sum_append, page008_eval H w D hD,
    page009_eval H w D hD, add_zero]

theorem group00Part004_support : ReplayCanonicalSupport (group00Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part004, List.flatMap_append]
  exact page008_support.append page009_support

/-- Page 005 of the coefficient contribution for group 00. -/
noncomputable def group00Part005 : List (ℚ × ReplayTerms) := page010 ++ page011

theorem group00Part005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part005.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part005, List.map_append, List.sum_append, page010_eval H w D hD,
    page011_eval H w D hD, add_zero]

theorem group00Part005_support : ReplayCanonicalSupport (group00Part005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part005, List.flatMap_append]
  exact page010_support.append page011_support

/-- Page 006 of the coefficient contribution for group 00. -/
noncomputable def group00Part006 : List (ℚ × ReplayTerms) := page012 ++ page013

theorem group00Part006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part006.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part006, List.map_append, List.sum_append, page012_eval H w D hD,
    page013_eval H w D hD, add_zero]

theorem group00Part006_support : ReplayCanonicalSupport (group00Part006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part006, List.flatMap_append]
  exact page012_support.append page013_support

/-- Page 007 of the coefficient contribution for group 00. -/
noncomputable def group00Part007 : List (ℚ × ReplayTerms) := page014 ++ page015

theorem group00Part007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part007.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part007, List.map_append, List.sum_append, page014_eval H w D hD,
    page015_eval H w D hD, add_zero]

theorem group00Part007_support : ReplayCanonicalSupport (group00Part007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part007, List.flatMap_append]
  exact page014_support.append page015_support

/-- Page 008 of the coefficient contribution for group 00. -/
noncomputable def group00Part008 : List (ℚ × ReplayTerms) := page016 ++ page017

theorem group00Part008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part008.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part008, List.map_append, List.sum_append, page016_eval H w D hD,
    page017_eval H w D hD, add_zero]

theorem group00Part008_support : ReplayCanonicalSupport (group00Part008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part008, List.flatMap_append]
  exact page016_support.append page017_support

/-- Page 009 of the coefficient contribution for group 00. -/
noncomputable def group00Part009 : List (ℚ × ReplayTerms) := page018 ++ page019

theorem group00Part009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part009.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part009, List.map_append, List.sum_append, page018_eval H w D hD,
    page019_eval H w D hD, add_zero]

theorem group00Part009_support : ReplayCanonicalSupport (group00Part009.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part009, List.flatMap_append]
  exact page018_support.append page019_support

/-- Page 010 of the coefficient contribution for group 00. -/
noncomputable def group00Part010 : List (ℚ × ReplayTerms) := page020 ++ page021

theorem group00Part010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part010.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part010, List.map_append, List.sum_append, page020_eval H w D hD,
    page021_eval H w D hD, add_zero]

theorem group00Part010_support : ReplayCanonicalSupport (group00Part010.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part010, List.flatMap_append]
  exact page020_support.append page021_support

/-- Page 011 of the coefficient contribution for group 00. -/
noncomputable def group00Part011 : List (ℚ × ReplayTerms) := page022 ++ page023

theorem group00Part011_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part011.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part011, List.map_append, List.sum_append, page022_eval H w D hD,
    page023_eval H w D hD, add_zero]

theorem group00Part011_support : ReplayCanonicalSupport (group00Part011.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part011, List.flatMap_append]
  exact page022_support.append page023_support

/-- Page 012 of the coefficient contribution for group 00. -/
noncomputable def group00Part012 : List (ℚ × ReplayTerms) := page024 ++ page025

theorem group00Part012_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part012.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part012, List.map_append, List.sum_append, page024_eval H w D hD,
    page025_eval H w D hD, add_zero]

theorem group00Part012_support : ReplayCanonicalSupport (group00Part012.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part012, List.flatMap_append]
  exact page024_support.append page025_support

/-- Page 013 of the coefficient contribution for group 00. -/
noncomputable def group00Part013 : List (ℚ × ReplayTerms) := page026 ++ page027

theorem group00Part013_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part013.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part013, List.map_append, List.sum_append, page026_eval H w D hD,
    page027_eval H w D hD, add_zero]

theorem group00Part013_support : ReplayCanonicalSupport (group00Part013.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part013, List.flatMap_append]
  exact page026_support.append page027_support

/-- Page 014 of the coefficient contribution for group 00. -/
noncomputable def group00Part014 : List (ℚ × ReplayTerms) := page028 ++ page029

theorem group00Part014_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part014.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part014, List.map_append, List.sum_append, page028_eval H w D hD,
    page029_eval H w D hD, add_zero]

theorem group00Part014_support : ReplayCanonicalSupport (group00Part014.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part014, List.flatMap_append]
  exact page028_support.append page029_support

/-- Page 015 of the coefficient contribution for group 00. -/
noncomputable def group00Part015 : List (ℚ × ReplayTerms) := page030 ++ page031

theorem group00Part015_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part015.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part015, List.map_append, List.sum_append, page030_eval H w D hD,
    page031_eval H w D hD, add_zero]

theorem group00Part015_support : ReplayCanonicalSupport (group00Part015.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part015, List.flatMap_append]
  exact page030_support.append page031_support

/-- Page 016 of the coefficient contribution for group 00. -/
noncomputable def group00Part016 : List (ℚ × ReplayTerms) := page032 ++ page033

theorem group00Part016_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part016.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part016, List.map_append, List.sum_append, page032_eval H w D hD,
    page033_eval H w D hD, add_zero]

theorem group00Part016_support : ReplayCanonicalSupport (group00Part016.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part016, List.flatMap_append]
  exact page032_support.append page033_support

/-- Page 017 of the coefficient contribution for group 00. -/
noncomputable def group00Part017 : List (ℚ × ReplayTerms) := page034 ++ page035

theorem group00Part017_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part017.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part017, List.map_append, List.sum_append, page034_eval H w D hD,
    page035_eval H w D hD, add_zero]

theorem group00Part017_support : ReplayCanonicalSupport (group00Part017.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part017, List.flatMap_append]
  exact page034_support.append page035_support

/-- Page 018 of the coefficient contribution for group 00. -/
noncomputable def group00Part018 : List (ℚ × ReplayTerms) := page036 ++ page037

theorem group00Part018_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part018.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part018, List.map_append, List.sum_append, page036_eval H w D hD,
    page037_eval H w D hD, add_zero]

theorem group00Part018_support : ReplayCanonicalSupport (group00Part018.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part018, List.flatMap_append]
  exact page036_support.append page037_support

/-- Page 019 of the coefficient contribution for group 00. -/
noncomputable def group00Part019 : List (ℚ × ReplayTerms) := page038 ++ page039

theorem group00Part019_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part019.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part019, List.map_append, List.sum_append, page038_eval H w D hD,
    page039_eval H w D hD, add_zero]

theorem group00Part019_support : ReplayCanonicalSupport (group00Part019.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part019, List.flatMap_append]
  exact page038_support.append page039_support

/-- Page 020 of the coefficient contribution for group 00. -/
noncomputable def group00Part020 : List (ℚ × ReplayTerms) := page040 ++ page041

theorem group00Part020_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part020.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part020, List.map_append, List.sum_append, page040_eval H w D hD,
    page041_eval H w D hD, add_zero]

theorem group00Part020_support : ReplayCanonicalSupport (group00Part020.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part020, List.flatMap_append]
  exact page040_support.append page041_support

/-- Page 021 of the coefficient contribution for group 00. -/
noncomputable def group00Part021 : List (ℚ × ReplayTerms) := page042 ++ page043

theorem group00Part021_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part021.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part021, List.map_append, List.sum_append, page042_eval H w D hD,
    page043_eval H w D hD, add_zero]

theorem group00Part021_support : ReplayCanonicalSupport (group00Part021.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part021, List.flatMap_append]
  exact page042_support.append page043_support

/-- Page 022 of the coefficient contribution for group 00. -/
noncomputable def group00Part022 : List (ℚ × ReplayTerms) := page044 ++ page045

theorem group00Part022_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part022.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part022, List.map_append, List.sum_append, page044_eval H w D hD,
    page045_eval H w D hD, add_zero]

theorem group00Part022_support : ReplayCanonicalSupport (group00Part022.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part022, List.flatMap_append]
  exact page044_support.append page045_support

/-- Page 023 of the coefficient contribution for group 00. -/
noncomputable def group00Part023 : List (ℚ × ReplayTerms) := page046 ++ page047

theorem group00Part023_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part023.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part023, List.map_append, List.sum_append, page046_eval H w D hD,
    page047_eval H w D hD, add_zero]

theorem group00Part023_support : ReplayCanonicalSupport (group00Part023.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part023, List.flatMap_append]
  exact page046_support.append page047_support

/-- Page 024 of the coefficient contribution for group 00. -/
noncomputable def group00Part024 : List (ℚ × ReplayTerms) := page048 ++ page049

theorem group00Part024_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part024.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part024, List.map_append, List.sum_append, page048_eval H w D hD,
    page049_eval H w D hD, add_zero]

theorem group00Part024_support : ReplayCanonicalSupport (group00Part024.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part024, List.flatMap_append]
  exact page048_support.append page049_support

/-- Page 025 of the coefficient contribution for group 00. -/
noncomputable def group00Part025 : List (ℚ × ReplayTerms) := page050 ++ page051

theorem group00Part025_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part025.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part025, List.map_append, List.sum_append, page050_eval H w D hD,
    page051_eval H w D hD, add_zero]

theorem group00Part025_support : ReplayCanonicalSupport (group00Part025.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part025, List.flatMap_append]
  exact page050_support.append page051_support

/-- Page 026 of the coefficient contribution for group 00. -/
noncomputable def group00Part026 : List (ℚ × ReplayTerms) := page052 ++ page053

theorem group00Part026_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part026.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part026, List.map_append, List.sum_append, page052_eval H w D hD,
    page053_eval H w D hD, add_zero]

theorem group00Part026_support : ReplayCanonicalSupport (group00Part026.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part026, List.flatMap_append]
  exact page052_support.append page053_support

/-- Page 027 of the coefficient contribution for group 00. -/
noncomputable def group00Part027 : List (ℚ × ReplayTerms) := page054 ++ page055

theorem group00Part027_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part027.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part027, List.map_append, List.sum_append, page054_eval H w D hD,
    page055_eval H w D hD, add_zero]

theorem group00Part027_support : ReplayCanonicalSupport (group00Part027.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part027, List.flatMap_append]
  exact page054_support.append page055_support

/-- Page 028 of the coefficient contribution for group 00. -/
noncomputable def group00Part028 : List (ℚ × ReplayTerms) := page056 ++ page057

theorem group00Part028_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part028.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part028, List.map_append, List.sum_append, page056_eval H w D hD,
    page057_eval H w D hD, add_zero]

theorem group00Part028_support : ReplayCanonicalSupport (group00Part028.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part028, List.flatMap_append]
  exact page056_support.append page057_support

/-- Page 029 of the coefficient contribution for group 00. -/
noncomputable def group00Part029 : List (ℚ × ReplayTerms) := page058 ++ page059

theorem group00Part029_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part029.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part029, List.map_append, List.sum_append, page058_eval H w D hD,
    page059_eval H w D hD, add_zero]

theorem group00Part029_support : ReplayCanonicalSupport (group00Part029.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part029, List.flatMap_append]
  exact page058_support.append page059_support

/-- Page 030 of the coefficient contribution for group 00. -/
noncomputable def group00Part030 : List (ℚ × ReplayTerms) := page060 ++ page061

theorem group00Part030_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part030.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part030, List.map_append, List.sum_append, page060_eval H w D hD,
    page061_eval H w D hD, add_zero]

theorem group00Part030_support : ReplayCanonicalSupport (group00Part030.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part030, List.flatMap_append]
  exact page060_support.append page061_support

/-- Page 031 of the coefficient contribution for group 00. -/
noncomputable def group00Part031 : List (ℚ × ReplayTerms) := page062 ++ page063

theorem group00Part031_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part031.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part031, List.map_append, List.sum_append, page062_eval H w D hD,
    page063_eval H w D hD, add_zero]

theorem group00Part031_support : ReplayCanonicalSupport (group00Part031.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part031, List.flatMap_append]
  exact page062_support.append page063_support

/-- Page 032 of the coefficient contribution for group 00. -/
noncomputable def group00Part032 : List (ℚ × ReplayTerms) := page064 ++ page065

theorem group00Part032_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part032.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part032, List.map_append, List.sum_append, page064_eval H w D hD,
    page065_eval H w D hD, add_zero]

theorem group00Part032_support : ReplayCanonicalSupport (group00Part032.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part032, List.flatMap_append]
  exact page064_support.append page065_support

/-- Page 033 of the coefficient contribution for group 00. -/
noncomputable def group00Part033 : List (ℚ × ReplayTerms) := page066 ++ page067

theorem group00Part033_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part033.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part033, List.map_append, List.sum_append, page066_eval H w D hD,
    page067_eval H w D hD, add_zero]

theorem group00Part033_support : ReplayCanonicalSupport (group00Part033.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part033, List.flatMap_append]
  exact page066_support.append page067_support

/-- Page 034 of the coefficient contribution for group 00. -/
noncomputable def group00Part034 : List (ℚ × ReplayTerms) := page068 ++ page069

theorem group00Part034_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part034.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part034, List.map_append, List.sum_append, page068_eval H w D hD,
    page069_eval H w D hD, add_zero]

theorem group00Part034_support : ReplayCanonicalSupport (group00Part034.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part034, List.flatMap_append]
  exact page068_support.append page069_support

/-- Page 035 of the coefficient contribution for group 00. -/
noncomputable def group00Part035 : List (ℚ × ReplayTerms) := page070 ++ page071

theorem group00Part035_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group00Part035.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group00Part035, List.map_append, List.sum_append, page070_eval H w D hD,
    page071_eval H w D hD, add_zero]

theorem group00Part035_support : ReplayCanonicalSupport (group00Part035.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part035, List.flatMap_append]
  exact page070_support.append page071_support

/-- Page 000 of the coefficient contribution for group 01. -/
noncomputable def group01Part000 : List (ℚ × ReplayTerms) := group00Part000 ++ group00Part001

theorem group01Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part000, List.map_append, List.sum_append, group00Part000_eval H w D hD,
    group00Part001_eval H w D hD, add_zero]

theorem group01Part000_support : ReplayCanonicalSupport (group01Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part000, List.flatMap_append]
  exact group00Part000_support.append group00Part001_support

/-- Page 001 of the coefficient contribution for group 01. -/
noncomputable def group01Part001 : List (ℚ × ReplayTerms) := group00Part002 ++ group00Part003

theorem group01Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part001, List.map_append, List.sum_append, group00Part002_eval H w D hD,
    group00Part003_eval H w D hD, add_zero]

theorem group01Part001_support : ReplayCanonicalSupport (group01Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part001, List.flatMap_append]
  exact group00Part002_support.append group00Part003_support

/-- Page 002 of the coefficient contribution for group 01. -/
noncomputable def group01Part002 : List (ℚ × ReplayTerms) := group00Part004 ++ group00Part005

theorem group01Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part002.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part002, List.map_append, List.sum_append, group00Part004_eval H w D hD,
    group00Part005_eval H w D hD, add_zero]

theorem group01Part002_support : ReplayCanonicalSupport (group01Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part002, List.flatMap_append]
  exact group00Part004_support.append group00Part005_support

/-- Page 003 of the coefficient contribution for group 01. -/
noncomputable def group01Part003 : List (ℚ × ReplayTerms) := group00Part006 ++ group00Part007

theorem group01Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part003.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part003, List.map_append, List.sum_append, group00Part006_eval H w D hD,
    group00Part007_eval H w D hD, add_zero]

theorem group01Part003_support : ReplayCanonicalSupport (group01Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part003, List.flatMap_append]
  exact group00Part006_support.append group00Part007_support

/-- Page 004 of the coefficient contribution for group 01. -/
noncomputable def group01Part004 : List (ℚ × ReplayTerms) := group00Part008 ++ group00Part009

theorem group01Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part004.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part004, List.map_append, List.sum_append, group00Part008_eval H w D hD,
    group00Part009_eval H w D hD, add_zero]

theorem group01Part004_support : ReplayCanonicalSupport (group01Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part004, List.flatMap_append]
  exact group00Part008_support.append group00Part009_support

/-- Page 005 of the coefficient contribution for group 01. -/
noncomputable def group01Part005 : List (ℚ × ReplayTerms) := group00Part010 ++ group00Part011

theorem group01Part005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part005.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part005, List.map_append, List.sum_append, group00Part010_eval H w D hD,
    group00Part011_eval H w D hD, add_zero]

theorem group01Part005_support : ReplayCanonicalSupport (group01Part005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part005, List.flatMap_append]
  exact group00Part010_support.append group00Part011_support

/-- Page 006 of the coefficient contribution for group 01. -/
noncomputable def group01Part006 : List (ℚ × ReplayTerms) := group00Part012 ++ group00Part013

theorem group01Part006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part006.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part006, List.map_append, List.sum_append, group00Part012_eval H w D hD,
    group00Part013_eval H w D hD, add_zero]

theorem group01Part006_support : ReplayCanonicalSupport (group01Part006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part006, List.flatMap_append]
  exact group00Part012_support.append group00Part013_support

/-- Page 007 of the coefficient contribution for group 01. -/
noncomputable def group01Part007 : List (ℚ × ReplayTerms) := group00Part014 ++ group00Part015

theorem group01Part007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part007.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part007, List.map_append, List.sum_append, group00Part014_eval H w D hD,
    group00Part015_eval H w D hD, add_zero]

theorem group01Part007_support : ReplayCanonicalSupport (group01Part007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part007, List.flatMap_append]
  exact group00Part014_support.append group00Part015_support

/-- Page 008 of the coefficient contribution for group 01. -/
noncomputable def group01Part008 : List (ℚ × ReplayTerms) := group00Part016 ++ group00Part017

theorem group01Part008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part008.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part008, List.map_append, List.sum_append, group00Part016_eval H w D hD,
    group00Part017_eval H w D hD, add_zero]

theorem group01Part008_support : ReplayCanonicalSupport (group01Part008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part008, List.flatMap_append]
  exact group00Part016_support.append group00Part017_support

/-- Page 009 of the coefficient contribution for group 01. -/
noncomputable def group01Part009 : List (ℚ × ReplayTerms) := group00Part018 ++ group00Part019

theorem group01Part009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part009.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part009, List.map_append, List.sum_append, group00Part018_eval H w D hD,
    group00Part019_eval H w D hD, add_zero]

theorem group01Part009_support : ReplayCanonicalSupport (group01Part009.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part009, List.flatMap_append]
  exact group00Part018_support.append group00Part019_support

/-- Page 010 of the coefficient contribution for group 01. -/
noncomputable def group01Part010 : List (ℚ × ReplayTerms) := group00Part020 ++ group00Part021

theorem group01Part010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part010.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part010, List.map_append, List.sum_append, group00Part020_eval H w D hD,
    group00Part021_eval H w D hD, add_zero]

theorem group01Part010_support : ReplayCanonicalSupport (group01Part010.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part010, List.flatMap_append]
  exact group00Part020_support.append group00Part021_support

/-- Page 011 of the coefficient contribution for group 01. -/
noncomputable def group01Part011 : List (ℚ × ReplayTerms) := group00Part022 ++ group00Part023

theorem group01Part011_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part011.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part011, List.map_append, List.sum_append, group00Part022_eval H w D hD,
    group00Part023_eval H w D hD, add_zero]

theorem group01Part011_support : ReplayCanonicalSupport (group01Part011.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part011, List.flatMap_append]
  exact group00Part022_support.append group00Part023_support

/-- Page 012 of the coefficient contribution for group 01. -/
noncomputable def group01Part012 : List (ℚ × ReplayTerms) := group00Part024 ++ group00Part025

theorem group01Part012_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part012.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part012, List.map_append, List.sum_append, group00Part024_eval H w D hD,
    group00Part025_eval H w D hD, add_zero]

theorem group01Part012_support : ReplayCanonicalSupport (group01Part012.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part012, List.flatMap_append]
  exact group00Part024_support.append group00Part025_support

/-- Page 013 of the coefficient contribution for group 01. -/
noncomputable def group01Part013 : List (ℚ × ReplayTerms) := group00Part026 ++ group00Part027

theorem group01Part013_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part013.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part013, List.map_append, List.sum_append, group00Part026_eval H w D hD,
    group00Part027_eval H w D hD, add_zero]

theorem group01Part013_support : ReplayCanonicalSupport (group01Part013.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part013, List.flatMap_append]
  exact group00Part026_support.append group00Part027_support

/-- Page 014 of the coefficient contribution for group 01. -/
noncomputable def group01Part014 : List (ℚ × ReplayTerms) := group00Part028 ++ group00Part029

theorem group01Part014_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part014.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part014, List.map_append, List.sum_append, group00Part028_eval H w D hD,
    group00Part029_eval H w D hD, add_zero]

theorem group01Part014_support : ReplayCanonicalSupport (group01Part014.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part014, List.flatMap_append]
  exact group00Part028_support.append group00Part029_support

/-- Page 015 of the coefficient contribution for group 01. -/
noncomputable def group01Part015 : List (ℚ × ReplayTerms) := group00Part030 ++ group00Part031

theorem group01Part015_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part015.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part015, List.map_append, List.sum_append, group00Part030_eval H w D hD,
    group00Part031_eval H w D hD, add_zero]

theorem group01Part015_support : ReplayCanonicalSupport (group01Part015.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part015, List.flatMap_append]
  exact group00Part030_support.append group00Part031_support

/-- Page 016 of the coefficient contribution for group 01. -/
noncomputable def group01Part016 : List (ℚ × ReplayTerms) := group00Part032 ++ group00Part033

theorem group01Part016_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part016.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part016, List.map_append, List.sum_append, group00Part032_eval H w D hD,
    group00Part033_eval H w D hD, add_zero]

theorem group01Part016_support : ReplayCanonicalSupport (group01Part016.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part016, List.flatMap_append]
  exact group00Part032_support.append group00Part033_support

/-- Page 017 of the coefficient contribution for group 01. -/
noncomputable def group01Part017 : List (ℚ × ReplayTerms) := group00Part034 ++ group00Part035

theorem group01Part017_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group01Part017.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group01Part017, List.map_append, List.sum_append, group00Part034_eval H w D hD,
    group00Part035_eval H w D hD, add_zero]

theorem group01Part017_support : ReplayCanonicalSupport (group01Part017.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part017, List.flatMap_append]
  exact group00Part034_support.append group00Part035_support

/-- Page 000 of the coefficient contribution for group 02. -/
noncomputable def group02Part000 : List (ℚ × ReplayTerms) := group01Part000 ++ group01Part001

theorem group02Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part000, List.map_append, List.sum_append, group01Part000_eval H w D hD,
    group01Part001_eval H w D hD, add_zero]

theorem group02Part000_support : ReplayCanonicalSupport (group02Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part000, List.flatMap_append]
  exact group01Part000_support.append group01Part001_support

/-- Page 001 of the coefficient contribution for group 02. -/
noncomputable def group02Part001 : List (ℚ × ReplayTerms) := group01Part002 ++ group01Part003

theorem group02Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part001, List.map_append, List.sum_append, group01Part002_eval H w D hD,
    group01Part003_eval H w D hD, add_zero]

theorem group02Part001_support : ReplayCanonicalSupport (group02Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part001, List.flatMap_append]
  exact group01Part002_support.append group01Part003_support

/-- Page 002 of the coefficient contribution for group 02. -/
noncomputable def group02Part002 : List (ℚ × ReplayTerms) := group01Part004 ++ group01Part005

theorem group02Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part002.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part002, List.map_append, List.sum_append, group01Part004_eval H w D hD,
    group01Part005_eval H w D hD, add_zero]

theorem group02Part002_support : ReplayCanonicalSupport (group02Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part002, List.flatMap_append]
  exact group01Part004_support.append group01Part005_support

/-- Page 003 of the coefficient contribution for group 02. -/
noncomputable def group02Part003 : List (ℚ × ReplayTerms) := group01Part006 ++ group01Part007

theorem group02Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part003.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part003, List.map_append, List.sum_append, group01Part006_eval H w D hD,
    group01Part007_eval H w D hD, add_zero]

theorem group02Part003_support : ReplayCanonicalSupport (group02Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part003, List.flatMap_append]
  exact group01Part006_support.append group01Part007_support

/-- Page 004 of the coefficient contribution for group 02. -/
noncomputable def group02Part004 : List (ℚ × ReplayTerms) := group01Part008 ++ group01Part009

theorem group02Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part004.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part004, List.map_append, List.sum_append, group01Part008_eval H w D hD,
    group01Part009_eval H w D hD, add_zero]

theorem group02Part004_support : ReplayCanonicalSupport (group02Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part004, List.flatMap_append]
  exact group01Part008_support.append group01Part009_support

/-- Page 005 of the coefficient contribution for group 02. -/
noncomputable def group02Part005 : List (ℚ × ReplayTerms) := group01Part010 ++ group01Part011

theorem group02Part005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part005.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part005, List.map_append, List.sum_append, group01Part010_eval H w D hD,
    group01Part011_eval H w D hD, add_zero]

theorem group02Part005_support : ReplayCanonicalSupport (group02Part005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part005, List.flatMap_append]
  exact group01Part010_support.append group01Part011_support

/-- Page 006 of the coefficient contribution for group 02. -/
noncomputable def group02Part006 : List (ℚ × ReplayTerms) := group01Part012 ++ group01Part013

theorem group02Part006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part006.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part006, List.map_append, List.sum_append, group01Part012_eval H w D hD,
    group01Part013_eval H w D hD, add_zero]

theorem group02Part006_support : ReplayCanonicalSupport (group02Part006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part006, List.flatMap_append]
  exact group01Part012_support.append group01Part013_support

/-- Page 007 of the coefficient contribution for group 02. -/
noncomputable def group02Part007 : List (ℚ × ReplayTerms) := group01Part014 ++ group01Part015

theorem group02Part007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part007.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part007, List.map_append, List.sum_append, group01Part014_eval H w D hD,
    group01Part015_eval H w D hD, add_zero]

theorem group02Part007_support : ReplayCanonicalSupport (group02Part007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part007, List.flatMap_append]
  exact group01Part014_support.append group01Part015_support

/-- Page 008 of the coefficient contribution for group 02. -/
noncomputable def group02Part008 : List (ℚ × ReplayTerms) := group01Part016 ++ group01Part017

theorem group02Part008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group02Part008.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group02Part008, List.map_append, List.sum_append, group01Part016_eval H w D hD,
    group01Part017_eval H w D hD, add_zero]

theorem group02Part008_support : ReplayCanonicalSupport (group02Part008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part008, List.flatMap_append]
  exact group01Part016_support.append group01Part017_support

/-- Page 000 of the coefficient contribution for group 03. -/
noncomputable def group03Part000 : List (ℚ × ReplayTerms) := group02Part000 ++ group02Part001

theorem group03Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group03Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group03Part000, List.map_append, List.sum_append, group02Part000_eval H w D hD,
    group02Part001_eval H w D hD, add_zero]

theorem group03Part000_support : ReplayCanonicalSupport (group03Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part000, List.flatMap_append]
  exact group02Part000_support.append group02Part001_support

/-- Page 001 of the coefficient contribution for group 03. -/
noncomputable def group03Part001 : List (ℚ × ReplayTerms) := group02Part002 ++ group02Part003

theorem group03Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group03Part001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group03Part001, List.map_append, List.sum_append, group02Part002_eval H w D hD,
    group02Part003_eval H w D hD, add_zero]

theorem group03Part001_support : ReplayCanonicalSupport (group03Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part001, List.flatMap_append]
  exact group02Part002_support.append group02Part003_support

/-- Page 002 of the coefficient contribution for group 03. -/
noncomputable def group03Part002 : List (ℚ × ReplayTerms) := group02Part004 ++ group02Part005

theorem group03Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group03Part002.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group03Part002, List.map_append, List.sum_append, group02Part004_eval H w D hD,
    group02Part005_eval H w D hD, add_zero]

theorem group03Part002_support : ReplayCanonicalSupport (group03Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part002, List.flatMap_append]
  exact group02Part004_support.append group02Part005_support

/-- Page 003 of the coefficient contribution for group 03. -/
noncomputable def group03Part003 : List (ℚ × ReplayTerms) := group02Part006 ++ group02Part007

theorem group03Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group03Part003.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group03Part003, List.map_append, List.sum_append, group02Part006_eval H w D hD,
    group02Part007_eval H w D hD, add_zero]

theorem group03Part003_support : ReplayCanonicalSupport (group03Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part003, List.flatMap_append]
  exact group02Part006_support.append group02Part007_support

/-- Page 000 of the coefficient contribution for group 04. -/
noncomputable def group04Part000 : List (ℚ × ReplayTerms) := group03Part000 ++ group03Part001

theorem group04Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group04Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group04Part000, List.map_append, List.sum_append, group03Part000_eval H w D hD,
    group03Part001_eval H w D hD, add_zero]

theorem group04Part000_support : ReplayCanonicalSupport (group04Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group04Part000, List.flatMap_append]
  exact group03Part000_support.append group03Part001_support

/-- Page 001 of the coefficient contribution for group 04. -/
noncomputable def group04Part001 : List (ℚ × ReplayTerms) := group03Part002 ++ group03Part003

theorem group04Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group04Part001.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group04Part001, List.map_append, List.sum_append, group03Part002_eval H w D hD,
    group03Part003_eval H w D hD, add_zero]

theorem group04Part001_support : ReplayCanonicalSupport (group04Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group04Part001, List.flatMap_append]
  exact group03Part002_support.append group03Part003_support

/-- Page 000 of the coefficient contribution for group 05. -/
noncomputable def group05Part000 : List (ℚ × ReplayTerms) := group04Part000 ++ group04Part001

theorem group05Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group05Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group05Part000, List.map_append, List.sum_append, group04Part000_eval H w D hD,
    group04Part001_eval H w D hD, add_zero]

theorem group05Part000_support : ReplayCanonicalSupport (group05Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group05Part000, List.flatMap_append]
  exact group04Part000_support.append group04Part001_support

/-- Page 000 of the coefficient contribution for group 06. -/
noncomputable def group06Part000 : List (ℚ × ReplayTerms) := group05Part000 ++ group02Part008

theorem group06Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
      (group06Part000.map (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted
      H w D)).sum = 0 := by
  simp only [group06Part000, List.map_append, List.sum_append, group05Part000_eval H w D hD,
    group02Part008_eval H w D hD, add_zero]

theorem group06Part000_support : ReplayCanonicalSupport (group06Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group06Part000, List.flatMap_append]
  exact group05Part000_support.append group02Part008_support

end EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore
end
end
