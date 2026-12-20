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
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block000
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block040
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block080
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block120
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block160
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block200
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block240
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block280
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block320
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block326
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block338
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Block346
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedSource
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedDegree
public import LeanPool.ErdosNesetril.Certificate.ReplayCertifiedSupport.Objective

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks

open AssemblyComposedAtoms (atom)
open AssemblyComposedWindow (windowEntries)
open AssemblyComposedFrontier (windowEntries_append windowEntriesPageSlice)


universe u

/-- The data at page 000 of the chunked certificate array. -/
noncomputable def page000 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block001.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block003.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block004.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block005.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block006.terms)]

theorem page000partition3 : EN.Certificate.ReplayVerifiedBlock.Block003.terms =
    EN.Certificate.ReplayVerifiedBlock.Block003.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block003.termSlice 8 1 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block003.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block003.termSlice 0 9 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block003.termSlice_append 0 8 1 (by decide)]

theorem page000partition4 : EN.Certificate.ReplayVerifiedBlock.Block004.terms =
    EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block004.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block004.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block004.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block004.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block004.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block004.termSlice_append 24 8 2 (by decide)]

theorem page000partition5 : EN.Certificate.ReplayVerifiedBlock.Block005.terms =
    EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block005.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block005.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block005.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block005.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block005.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block005.termSlice_append 24 8 2 (by decide)]

theorem page000partition6 : EN.Certificate.ReplayVerifiedBlock.Block006.terms =
    EN.Certificate.ReplayVerifiedBlock.Block006.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block006.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block006.termSlice 16 7 (by decide))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block006.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block006.termSlice 0 23 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block006.termSlice_append 0 8 15 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block006.termSlice_append 8 8 7 (by decide)]

theorem page000_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 19 = page000.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 19 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource005Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource005Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource006Rows016Count007.source,
      EN.Certificate.ReplayResidualRows.BlockSource007.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page000, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page000partition3, page000partition4, page000partition5, page000partition6,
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
    EN.Certificate.ReplayResidualRows.BlockSource005Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource005Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource005Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource005Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource005Rows032Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource006Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource006Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource006Rows016Count007.source,
    EN.Certificate.ReplayResidualRows.BlockSource007.source]

theorem page000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page000, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block001.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block003.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block004.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block005.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block006.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page000_support : ReplayCanonicalSupport (page000.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page000, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block001.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block003.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block004.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block005.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block006.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 001 of the chunked certificate array. -/
noncomputable def page001 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block009.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block011.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block012.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block013.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block014.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block015.terms)]

theorem page001partition1 : EN.Certificate.ReplayVerifiedBlock.Block009.terms =
    EN.Certificate.ReplayVerifiedBlock.Block009.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block009.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block009.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block009.termSlice 24 6 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block009.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block009.termSlice 0 30 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block009.termSlice_append 0 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block009.termSlice_append 8 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block009.termSlice_append 16 8 6 (by decide)]

theorem page001partition3 : EN.Certificate.ReplayVerifiedBlock.Block011.terms =
    EN.Certificate.ReplayVerifiedBlock.Block011.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block011.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block011.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block011.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block011.termSlice_append 0 8 2 (by decide)]

theorem page001partition4 : EN.Certificate.ReplayVerifiedBlock.Block012.terms =
    EN.Certificate.ReplayVerifiedBlock.Block012.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block012.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block012.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block012.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block012.termSlice_append 0 8 2 (by decide)]

theorem page001partition5 : EN.Certificate.ReplayVerifiedBlock.Block013.terms =
    EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 32 3 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block013.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block013.termSlice 0 35 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block013.termSlice_append 0 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block013.termSlice_append 8 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block013.termSlice_append 16 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block013.termSlice_append 24 8 3 (by decide)]

theorem page001partition6 : EN.Certificate.ReplayVerifiedBlock.Block014.terms =
    EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 32 3 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block014.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block014.termSlice 0 35 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block014.termSlice_append 0 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block014.termSlice_append 8 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block014.termSlice_append 16 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block014.termSlice_append 24 8 3 (by decide)]

theorem page001partition7 : EN.Certificate.ReplayVerifiedBlock.Block015.terms =
    EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 32 3 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block015.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block015.termSlice 0 35 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block015.termSlice_append 0 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block015.termSlice_append 8 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block015.termSlice_append 16 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block015.termSlice_append 24 8 3 (by decide)]

theorem page001_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1160 25 = page001.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1160 25 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource015Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource015Rows032Count003.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page001, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page001partition1, page001partition3, page001partition4, page001partition5,
      page001partition6, page001partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource015Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource015Rows032Count003.source]

theorem page001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page001.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page001, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block009.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block011.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block012.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block013.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block014.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block015.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))))

theorem page001_support : ReplayCanonicalSupport (page001.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page001, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block009.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block011.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block012.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block013.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block014.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block015.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))

/-- The data at page 002 of the chunked certificate array. -/
noncomputable def page002 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block016.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block017.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block018.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block019.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block020.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block021.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block022.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block023.terms)]

theorem page002partition0 : EN.Certificate.ReplayVerifiedBlock.Block016.terms =
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block016.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block016.termSlice_append 48 8 2 (by decide)]

theorem page002partition1 : EN.Certificate.ReplayVerifiedBlock.Block017.terms =
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block017.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block017.termSlice_append 48 8 2 (by decide)]

theorem page002partition2 : EN.Certificate.ReplayVerifiedBlock.Block018.terms =
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block018.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block018.termSlice_append 48 8 2 (by decide)]

theorem page002partition3 : EN.Certificate.ReplayVerifiedBlock.Block019.terms =
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block019.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block019.termSlice_append 48 8 2 (by decide)]

theorem page002partition4 : EN.Certificate.ReplayVerifiedBlock.Block020.terms =
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block020.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block020.termSlice_append 48 8 2 (by decide)]

theorem page002partition5 : EN.Certificate.ReplayVerifiedBlock.Block021.terms =
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block021.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block021.termSlice_append 48 8 2 (by decide)]

theorem page002partition6 : EN.Certificate.ReplayVerifiedBlock.Block022.terms =
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block022.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block022.termSlice_append 48 8 2 (by decide)]

theorem page002partition7 : EN.Certificate.ReplayVerifiedBlock.Block023.terms =
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block023.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block023.termSlice_append 48 8 2 (by decide)]

theorem page002_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 64 = page002.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 64 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource019Rows048Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource023Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource023Rows056Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page002, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page002partition0, page002partition1, page002partition2, page002partition3,
      page002partition4, page002partition5, page002partition6, page002partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource019Rows048Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource023Rows048Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource023Rows056Count002.source]

theorem page002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page002.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page002, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block016.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block017.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block018.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block019.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block020.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block021.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block022.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block023.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page002_support : ReplayCanonicalSupport (page002.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page002, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block016.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block017.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block018.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block019.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block020.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block021.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block022.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block023.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 003 of the chunked certificate array. -/
noncomputable def page003 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block024.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block025.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block026.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block027.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block028.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block029.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block030.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block031.terms)]

theorem page003partition0 : EN.Certificate.ReplayVerifiedBlock.Block024.terms =
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block024.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block024.termSlice_append 48 8 2 (by decide)]

theorem page003partition1 : EN.Certificate.ReplayVerifiedBlock.Block025.terms =
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block025.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block025.termSlice_append 48 8 2 (by decide)]

theorem page003partition2 : EN.Certificate.ReplayVerifiedBlock.Block026.terms =
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 56 2 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block026.termSlice 0 58 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 0 8 50 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 8 8 42 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 16 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 24 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 32 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 40 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block026.termSlice_append 48 8 2 (by decide)]

theorem page003partition3 : EN.Certificate.ReplayVerifiedBlock.Block027.terms =
    EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block027.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block027.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block027.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block027.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block027.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block027.termSlice_append 24 8 6 (by decide)]

theorem page003partition4 : EN.Certificate.ReplayVerifiedBlock.Block028.terms =
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 64 5 (by decide))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block028.termSlice 0 69 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 0 8 61 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 8 8 53 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 16 8 45 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 24 8 37 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 32 8 29 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 40 8 21 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 48 8 13 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block028.termSlice_append 56 8 5 (by decide)]

theorem page003partition5 : EN.Certificate.ReplayVerifiedBlock.Block029.terms =
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 64 5 (by decide))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block029.termSlice 0 69 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 0 8 61 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 8 8 53 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 16 8 45 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 24 8 37 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 32 8 29 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 40 8 21 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 48 8 13 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block029.termSlice_append 56 8 5 (by decide)]

theorem page003partition6 : EN.Certificate.ReplayVerifiedBlock.Block030.terms =
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 64 5 (by decide))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block030.termSlice 0 69 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 0 8 61 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 8 8 53 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 16 8 45 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 24 8 37 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 32 8 29 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 40 8 21 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 48 8 13 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block030.termSlice_append 56 8 5 (by decide)]

theorem page003partition7 : EN.Certificate.ReplayVerifiedBlock.Block031.terms =
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 64 5 (by decide))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block031.termSlice 0 69 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 0 8 61 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 8 8 53 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 16 8 45 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 24 8 37 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 32 8 29 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 40 8 21 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 48 8 13 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block031.termSlice_append 56 8 5 (by decide)]

theorem page003_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1249 65 = page003.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1249 65 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource028Rows008Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource031Rows048Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource031Rows064Count005.source] := by
    calc
      windowEntries atom 1249 65 =
        windowEntries atom 1249 31 ++
          (windowEntries atom 1280 32 ++
          (windowEntries atom 1312 2)) := by
          rw [windowEntries_append atom 1249 31 34,
            windowEntries_append atom 1280 32 2]
      _ = _ := by
        rw [windowEntriesPageSlice 39 1 31 AssemblyComposedAtoms.page039
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 40 0 32 AssemblyComposedAtoms.page040
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 41 0 2 AssemblyComposedAtoms.page041
            (by checked_rfl) (by decide +kernel) (by decide)]
        rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page003, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page003partition0, page003partition1, page003partition2, page003partition3,
      page003partition4, page003partition5, page003partition6, page003partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource028Rows008Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource031Rows048Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource031Rows056Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource031Rows064Count005.source]

theorem page003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page003.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page003, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block024.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block025.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block026.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block027.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block028.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block029.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block030.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block031.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page003_support : ReplayCanonicalSupport (page003.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page003, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block024.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block025.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block026.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block027.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block028.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block029.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block030.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block031.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 004 of the chunked certificate array. -/
noncomputable def page004 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block032.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block033.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block037.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block038.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block039.terms)]

theorem page004partition0 : EN.Certificate.ReplayVerifiedBlock.Block032.terms =
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 64 5 (by decide))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block032.termSlice 0 69 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 0 8 61 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 8 8 53 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 16 8 45 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 24 8 37 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 32 8 29 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 40 8 21 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 48 8 13 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block032.termSlice_append 56 8 5 (by decide)]

theorem page004partition1 : EN.Certificate.ReplayVerifiedBlock.Block033.terms =
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 56 4 (by decide)))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block033.termSlice 0 60 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 0 8 52 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 8 8 44 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 16 8 36 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 24 8 28 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 32 8 20 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 40 8 12 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block033.termSlice_append 48 8 4 (by decide)]

theorem page004partition5 : EN.Certificate.ReplayVerifiedBlock.Block037.terms =
    EN.Certificate.ReplayVerifiedBlock.Block037.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block037.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block037.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block037.termSlice 24 3 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block037.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block037.termSlice 0 27 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block037.termSlice_append 0 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block037.termSlice_append 8 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block037.termSlice_append 16 8 3 (by decide)]

theorem page004partition6 : EN.Certificate.ReplayVerifiedBlock.Block038.terms =
    EN.Certificate.ReplayVerifiedBlock.Block038.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block038.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block038.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block038.termSlice 24 3 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block038.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block038.termSlice 0 27 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block038.termSlice_append 0 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block038.termSlice_append 8 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block038.termSlice_append 16 8 3 (by decide)]

theorem page004partition7 : EN.Certificate.ReplayVerifiedBlock.Block039.terms =
    EN.Certificate.ReplayVerifiedBlock.Block039.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block039.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block039.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block039.termSlice 24 3 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block039.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block039.termSlice 0 27 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block039.termSlice_append 0 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block039.termSlice_append 8 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block039.termSlice_append 16 8 3 (by decide)]

theorem page004_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 32 = page004.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 32 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource039Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource039Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource039Rows024Count003.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page004, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page004partition0, page004partition1, page004partition5, page004partition6,
      page004partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource039Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource039Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource039Rows024Count003.source]

theorem page004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page004.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page004, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block032.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block033.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block037.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block038.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block039.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page004_support : ReplayCanonicalSupport (page004.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page004, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block032.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block033.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block037.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block038.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block039.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 005 of the chunked certificate array. -/
noncomputable def page005 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block040.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block041.terms)]

theorem page005partition0 : EN.Certificate.ReplayVerifiedBlock.Block040.terms =
    EN.Certificate.ReplayVerifiedBlock.Block040.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block040.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block040.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block040.termSlice 24 3 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block040.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block040.termSlice 0 27 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block040.termSlice_append 0 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block040.termSlice_append 8 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block040.termSlice_append 16 8 3 (by decide)]

theorem page005_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1346 11 = page005.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1346 11 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource047.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page005, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page005partition0,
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
    EN.Certificate.ReplayResidualRows.BlockSource047.source]

theorem page005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page005.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page005, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block040.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block041.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page005_support : ReplayCanonicalSupport (page005.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page005, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block040.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block041.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 006 of the chunked certificate array. -/
noncomputable def page006 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block051.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block052.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block053.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block054.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block055.terms)]

theorem page006partition3 : EN.Certificate.ReplayVerifiedBlock.Block051.terms =
    EN.Certificate.ReplayVerifiedBlock.Block051.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block051.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block051.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block051.termSlice 24 8 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block051.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block051.termSlice 0 32 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block051.termSlice_append 0 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block051.termSlice_append 8 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block051.termSlice_append 16 8 8 (by decide)]

theorem page006partition4 : EN.Certificate.ReplayVerifiedBlock.Block052.terms =
    EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block052.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block052.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block052.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block052.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block052.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block052.termSlice_append 24 8 2 (by decide)]

theorem page006partition5 : EN.Certificate.ReplayVerifiedBlock.Block053.terms =
    EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block053.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block053.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block053.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block053.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block053.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block053.termSlice_append 24 8 2 (by decide)]

theorem page006partition6 : EN.Certificate.ReplayVerifiedBlock.Block054.terms =
    EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block054.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block054.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block054.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block054.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block054.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block054.termSlice_append 24 8 2 (by decide)]

theorem page006partition7 : EN.Certificate.ReplayVerifiedBlock.Block055.terms =
    EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block055.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block055.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block055.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block055.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block055.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block055.termSlice_append 24 8 2 (by decide)]

theorem page006_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 27 = page006.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 27 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource054Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource054Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource055Rows032Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page006, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page006partition3, page006partition4, page006partition5, page006partition6,
      page006partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource054Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource054Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource054Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource054Rows032Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource055Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource055Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource055Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource055Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource055Rows032Count002.source]

theorem page006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page006.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page006, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block051.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block052.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block053.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block054.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block055.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page006_support : ReplayCanonicalSupport (page006.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page006, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block051.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block052.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block053.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block054.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block055.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 007 of the chunked certificate array. -/
noncomputable def page007 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block056.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block057.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block058.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block059.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block063.terms)]

theorem page007partition0 : EN.Certificate.ReplayVerifiedBlock.Block056.terms =
    EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block056.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block056.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block056.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block056.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block056.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block056.termSlice_append 24 8 2 (by decide)]

theorem page007partition1 : EN.Certificate.ReplayVerifiedBlock.Block057.terms =
    EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block057.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block057.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block057.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block057.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block057.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block057.termSlice_append 24 8 2 (by decide)]

theorem page007partition2 : EN.Certificate.ReplayVerifiedBlock.Block058.terms =
    EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block058.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block058.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block058.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block058.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block058.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block058.termSlice_append 24 8 2 (by decide)]

theorem page007partition3 : EN.Certificate.ReplayVerifiedBlock.Block059.terms =
    EN.Certificate.ReplayVerifiedBlock.Block059.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block059.termSlice 8 8 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block059.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block059.termSlice 0 16 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block059.termSlice_append 0 8 8 (by decide)]

theorem page007partition7 : EN.Certificate.ReplayVerifiedBlock.Block063.terms =
    EN.Certificate.ReplayVerifiedBlock.Block063.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block063.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block063.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block063.termSlice 24 8 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block063.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block063.termSlice 0 32 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block063.termSlice_append 0 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block063.termSlice_append 8 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block063.termSlice_append 16 8 8 (by decide)]

theorem page007_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1384 24 = page007.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1384 24 = [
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
  simp only [page007, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page007partition0, page007partition1, page007partition2, page007partition3,
      page007partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource063Rows024Count008.source]

theorem page007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page007.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page007, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block056.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block057.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block058.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block059.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block063.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page007_support : ReplayCanonicalSupport (page007.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page007, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block056.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block057.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block058.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block059.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block063.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 008 of the chunked certificate array. -/
noncomputable def page008 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block070.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block071.terms)]

theorem page008partition6 : EN.Certificate.ReplayVerifiedBlock.Block070.terms =
    EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block070.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block070.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block070.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block070.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block070.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block070.termSlice_append 24 8 2 (by decide)]

theorem page008partition7 : EN.Certificate.ReplayVerifiedBlock.Block071.terms =
    EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block071.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block071.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block071.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block071.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block071.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block071.termSlice_append 24 8 2 (by decide)]

theorem page008_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 16 = page008.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 16 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource071Rows032Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page008, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page008partition6, page008partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource071Rows032Count002.source]

theorem page008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page008.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page008, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block070.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block071.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page008_support : ReplayCanonicalSupport (page008.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page008, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block070.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block071.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 009 of the chunked certificate array. -/
noncomputable def page009 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block072.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block073.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block074.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block075.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block076.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block077.terms)]

theorem page009partition0 : EN.Certificate.ReplayVerifiedBlock.Block072.terms =
    EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block072.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block072.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block072.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block072.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block072.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block072.termSlice_append 24 8 2 (by decide)]

theorem page009partition1 : EN.Certificate.ReplayVerifiedBlock.Block073.terms =
    EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block073.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block073.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block073.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block073.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block073.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block073.termSlice_append 24 8 2 (by decide)]

theorem page009partition2 : EN.Certificate.ReplayVerifiedBlock.Block074.terms =
    EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block074.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block074.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block074.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block074.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block074.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block074.termSlice_append 24 8 2 (by decide)]

theorem page009partition3 : EN.Certificate.ReplayVerifiedBlock.Block075.terms =
    EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block075.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block075.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block075.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block075.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block075.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block075.termSlice_append 24 8 2 (by decide)]

theorem page009partition4 : EN.Certificate.ReplayVerifiedBlock.Block076.terms =
    EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block076.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block076.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block076.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block076.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block076.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block076.termSlice_append 24 8 2 (by decide)]

theorem page009partition5 : EN.Certificate.ReplayVerifiedBlock.Block077.terms =
    EN.Certificate.ReplayVerifiedBlock.Block077.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block077.termSlice 8 8 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block077.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block077.termSlice 0 16 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block077.termSlice_append 0 8 8 (by decide)]

theorem page009_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1424 29 = page009.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1424 29 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource075Rows000Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource079.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page009, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page009partition0,
    page009partition1, page009partition2, page009partition3, page009partition4,
    page009partition5, EN.Certificate.ReplayResidualRows.BlockSource072Rows000Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource075Rows000Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource079.source]

theorem page009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page009.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page009, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block072.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block073.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block074.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block075.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block076.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block077.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))))

theorem page009_support : ReplayCanonicalSupport (page009.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page009, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block072.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block073.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block074.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block075.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block076.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block077.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))

/-- The data at page 010 of the chunked certificate array. -/
noncomputable def page010 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block081.terms)]

theorem page010partition1 : EN.Certificate.ReplayVerifiedBlock.Block081.terms =
    EN.Certificate.ReplayVerifiedBlock.Block081.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block081.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block081.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block081.termSlice 24 8 (by decide)))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block081.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block081.termSlice 0 32 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block081.termSlice_append 0 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block081.termSlice_append 8 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block081.termSlice_append 16 8 8 (by decide)]

theorem page010_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 11 = page010.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 11 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource087.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page010, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page010partition1,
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
    EN.Certificate.ReplayResidualRows.BlockSource087.source]

theorem page010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page010.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page010, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block081.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))

theorem page010_support : ReplayCanonicalSupport (page010.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page010, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block081.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))

/-- The data at page 011 of the chunked certificate array. -/
noncomputable def page011 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block088.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block089.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block090.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block091.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block092.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block093.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block094.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block095.terms)]

theorem page011partition0 : EN.Certificate.ReplayVerifiedBlock.Block088.terms =
    EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block088.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block088.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block088.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block088.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block088.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block088.termSlice_append 24 8 2 (by decide)]

theorem page011partition1 : EN.Certificate.ReplayVerifiedBlock.Block089.terms =
    EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block089.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block089.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block089.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block089.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block089.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block089.termSlice_append 24 8 2 (by decide)]

theorem page011partition2 : EN.Certificate.ReplayVerifiedBlock.Block090.terms =
    EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block090.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block090.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block090.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block090.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block090.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block090.termSlice_append 24 8 2 (by decide)]

theorem page011partition3 : EN.Certificate.ReplayVerifiedBlock.Block091.terms =
    EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block091.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block091.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block091.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block091.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block091.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block091.termSlice_append 24 8 2 (by decide)]

theorem page011partition4 : EN.Certificate.ReplayVerifiedBlock.Block092.terms =
    EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block092.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block092.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block092.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block092.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block092.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block092.termSlice_append 24 8 2 (by decide)]

theorem page011partition5 : EN.Certificate.ReplayVerifiedBlock.Block093.terms =
    EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block093.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block093.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block093.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block093.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block093.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block093.termSlice_append 24 8 2 (by decide)]

theorem page011partition6 : EN.Certificate.ReplayVerifiedBlock.Block094.terms =
    EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 32 2 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block094.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block094.termSlice 0 34 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block094.termSlice_append 0 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block094.termSlice_append 8 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block094.termSlice_append 16 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block094.termSlice_append 24 8 2 (by decide)]

theorem page011partition7 : EN.Certificate.ReplayVerifiedBlock.Block095.terms =
    EN.Certificate.ReplayVerifiedBlock.Block095.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block095.termSlice 8 8 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block095.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block095.termSlice 0 16 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block095.termSlice_append 0 8 8 (by decide)]

theorem page011_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1464 37 = page011.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1464 37 = [
      EN.Certificate.ReplayResidualRows.BlockSource088Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource088Rows032Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource089Rows016Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource095Rows008Count008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page011, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page011partition0, page011partition1, page011partition2, page011partition3,
      page011partition4, page011partition5, page011partition6, page011partition7,
    EN.Certificate.ReplayResidualRows.BlockSource088Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource088Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource088Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource088Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource088Rows032Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource089Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource089Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource089Rows016Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource095Rows008Count008.source]

theorem page011_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page011.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page011, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block088.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block089.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block090.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block091.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block092.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block093.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block094.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block095.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page011_support : ReplayCanonicalSupport (page011.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page011, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block088.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block089.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block090.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block091.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block092.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block093.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block094.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block095.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 012 of the chunked certificate array. -/
noncomputable def page012 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block096.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block097.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block098.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block099.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block100.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block101.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block102.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block103.terms)]

theorem page012partition2 : EN.Certificate.ReplayVerifiedBlock.Block098.terms =
    EN.Certificate.ReplayVerifiedBlock.Block098.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block098.termSlice 8 4 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block098.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block098.termSlice 0 12 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block098.termSlice_append 0 8 4 (by decide)]

theorem page012partition3 : EN.Certificate.ReplayVerifiedBlock.Block099.terms =
    EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 32 4 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block099.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block099.termSlice 0 36 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block099.termSlice_append 0 8 28 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block099.termSlice_append 8 8 20 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block099.termSlice_append 16 8 12 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block099.termSlice_append 24 8 4 (by decide)]

theorem page012partition6 : EN.Certificate.ReplayVerifiedBlock.Block102.terms =
    EN.Certificate.ReplayVerifiedBlock.Block102.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block102.termSlice 8 4 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block102.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block102.termSlice 0 12 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block102.termSlice_append 0 8 4 (by decide)]

theorem page012_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 14 = page012.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 14 = [
      EN.Certificate.ReplayResidualRows.BlockSource096.source,
      EN.Certificate.ReplayResidualRows.BlockSource097.source,
      EN.Certificate.ReplayResidualRows.BlockSource098Rows000Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource103.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page012, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page012partition2, page012partition3, page012partition6,
    EN.Certificate.ReplayResidualRows.BlockSource096.source,
    EN.Certificate.ReplayResidualRows.BlockSource097.source,
    EN.Certificate.ReplayResidualRows.BlockSource098Rows000Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource103.source]

theorem page012_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page012.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page012, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block096.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block097.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block098.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block099.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block100.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block101.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block102.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block103.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page012_support : ReplayCanonicalSupport (page012.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page012, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block096.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block097.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block098.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block099.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block100.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block101.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block102.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block103.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 013 of the chunked certificate array. -/
noncomputable def page013 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block104.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block105.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block106.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block107.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block108.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block109.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block110.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block111.terms)]

theorem page013partition0 : EN.Certificate.ReplayVerifiedBlock.Block104.terms =
    EN.Certificate.ReplayVerifiedBlock.Block104.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block104.termSlice 8 4 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block104.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block104.termSlice 0 12 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block104.termSlice_append 0 8 4 (by decide)]

theorem page013partition1 : EN.Certificate.ReplayVerifiedBlock.Block105.terms =
    EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 32 4 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block105.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block105.termSlice 0 36 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block105.termSlice_append 0 8 28 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block105.termSlice_append 8 8 20 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block105.termSlice_append 16 8 12 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block105.termSlice_append 24 8 4 (by decide)]

theorem page013partition3 : EN.Certificate.ReplayVerifiedBlock.Block107.terms =
    EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 40 8 (by decide)))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block107.termSlice 0 48 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_append 0 8 40 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_append 8 8 32 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_append 16 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_append 24 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block107.termSlice_append 32 8 8 (by decide)]

theorem page013_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1515 18 = page013.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1515 18 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource111Upper.source] := by
    rw [windowEntriesPageSlice 47 11 18 AssemblyComposedAtoms.page047
        (by checked_rfl) (by decide +kernel) (by decide)]
    rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page013, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page013partition0, page013partition1, page013partition3,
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
    EN.Certificate.ReplayResidualRows.BlockSource111Upper.source]

theorem page013_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page013.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page013, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block104.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block105.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block106.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block107.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block108.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block109.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block110.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block111.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page013_support : ReplayCanonicalSupport (page013.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page013, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block104.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block105.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block106.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block107.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block108.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block109.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block110.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block111.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 014 of the chunked certificate array. -/
noncomputable def page014 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block115.terms)]


theorem page014_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 8 = page014.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 8 = [
      EN.Certificate.ReplayResidualRows.BlockSource112.source,
      EN.Certificate.ReplayResidualRows.BlockSource113.source,
      EN.Certificate.ReplayResidualRows.BlockSource114.source,
      EN.Certificate.ReplayResidualRows.BlockSource115.source,
      EN.Certificate.ReplayResidualRows.BlockSource116.source,
      EN.Certificate.ReplayResidualRows.BlockSource117.source,
      EN.Certificate.ReplayResidualRows.BlockSource118.source,
      EN.Certificate.ReplayResidualRows.BlockSource119.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page014, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    EN.Certificate.ReplayResidualRows.BlockSource112.source,
    EN.Certificate.ReplayResidualRows.BlockSource113.source,
    EN.Certificate.ReplayResidualRows.BlockSource114.source,
    EN.Certificate.ReplayResidualRows.BlockSource115.source,
    EN.Certificate.ReplayResidualRows.BlockSource116.source,
    EN.Certificate.ReplayResidualRows.BlockSource117.source,
    EN.Certificate.ReplayResidualRows.BlockSource118.source,
    EN.Certificate.ReplayResidualRows.BlockSource119.source]

theorem page014_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page014.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page014, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block115.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))

theorem page014_support : ReplayCanonicalSupport (page014.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page014, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block115.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))

/-- The data at page 015 of the chunked certificate array. -/
noncomputable def page015 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block122.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block123.terms)]

theorem page015partition3 : EN.Certificate.ReplayVerifiedBlock.Block123.terms =
    EN.Certificate.ReplayVerifiedBlock.Block123.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block123.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block123.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block123.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block123.termSlice_append 0 8 5 (by decide)]

theorem page015_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1541 9 = page015.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1541 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource120.source,
      EN.Certificate.ReplayResidualRows.BlockSource121.source,
      EN.Certificate.ReplayResidualRows.BlockSource122.source,
      EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource124.source,
      EN.Certificate.ReplayResidualRows.BlockSource125.source,
      EN.Certificate.ReplayResidualRows.BlockSource126.source,
      EN.Certificate.ReplayResidualRows.BlockSource127.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page015, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page015partition3,
    EN.Certificate.ReplayResidualRows.BlockSource120.source,
    EN.Certificate.ReplayResidualRows.BlockSource121.source,
    EN.Certificate.ReplayResidualRows.BlockSource122.source,
    EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource124.source,
    EN.Certificate.ReplayResidualRows.BlockSource125.source,
    EN.Certificate.ReplayResidualRows.BlockSource126.source,
    EN.Certificate.ReplayResidualRows.BlockSource127.source]

theorem page015_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page015.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page015, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block122.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block123.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page015_support : ReplayCanonicalSupport (page015.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page015, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block122.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block123.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 016 of the chunked certificate array. -/
noncomputable def page016 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block130.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block131.terms)]

theorem page016partition3 : EN.Certificate.ReplayVerifiedBlock.Block131.terms =
    EN.Certificate.ReplayVerifiedBlock.Block131.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block131.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block131.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block131.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block131.termSlice_append 0 8 5 (by decide)]

theorem page016_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 9 = page016.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource128.source,
      EN.Certificate.ReplayResidualRows.BlockSource129.source,
      EN.Certificate.ReplayResidualRows.BlockSource130.source,
      EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource132.source,
      EN.Certificate.ReplayResidualRows.BlockSource133.source,
      EN.Certificate.ReplayResidualRows.BlockSource134.source,
      EN.Certificate.ReplayResidualRows.BlockSource135.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page016, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page016partition3,
    EN.Certificate.ReplayResidualRows.BlockSource128.source,
    EN.Certificate.ReplayResidualRows.BlockSource129.source,
    EN.Certificate.ReplayResidualRows.BlockSource130.source,
    EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource132.source,
    EN.Certificate.ReplayResidualRows.BlockSource133.source,
    EN.Certificate.ReplayResidualRows.BlockSource134.source,
    EN.Certificate.ReplayResidualRows.BlockSource135.source]

theorem page016_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page016.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page016, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block130.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block131.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page016_support : ReplayCanonicalSupport (page016.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page016, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block130.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block131.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 017 of the chunked certificate array. -/
noncomputable def page017 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block137.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block138.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block139.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block140.terms)]

theorem page017partition3 : EN.Certificate.ReplayVerifiedBlock.Block139.terms =
    EN.Certificate.ReplayVerifiedBlock.Block139.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block139.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block139.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block139.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block139.termSlice_append 0 8 2 (by decide)]

theorem page017partition4 : EN.Certificate.ReplayVerifiedBlock.Block140.terms =
    EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block140.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block140.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block140.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block140.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block140.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block140.termSlice_append 24 8 1 (by decide)]

theorem page017_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1559 13 = page017.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1559 13 = [
      EN.Certificate.ReplayResidualRows.BlockSource136.source,
      EN.Certificate.ReplayResidualRows.BlockSource137.source,
      EN.Certificate.ReplayResidualRows.BlockSource138.source,
      EN.Certificate.ReplayResidualRows.BlockSource139Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource139Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource140Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource141.source,
      EN.Certificate.ReplayResidualRows.BlockSource142.source,
      EN.Certificate.ReplayResidualRows.BlockSource143.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page017, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page017partition3, page017partition4,
    EN.Certificate.ReplayResidualRows.BlockSource136.source,
    EN.Certificate.ReplayResidualRows.BlockSource137.source,
    EN.Certificate.ReplayResidualRows.BlockSource138.source,
    EN.Certificate.ReplayResidualRows.BlockSource139Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource139Rows008Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource140Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource140Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource140Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource140Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource140Rows032Count001.source,
    EN.Certificate.ReplayResidualRows.BlockSource141.source,
    EN.Certificate.ReplayResidualRows.BlockSource142.source,
    EN.Certificate.ReplayResidualRows.BlockSource143.source]

theorem page017_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page017.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page017, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block137.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block138.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block139.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block140.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page017_support : ReplayCanonicalSupport (page017.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page017, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block137.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block138.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block139.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block140.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 018 of the chunked certificate array. -/
noncomputable def page018 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block145.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block148.terms)]

theorem page018partition4 : EN.Certificate.ReplayVerifiedBlock.Block148.terms =
    EN.Certificate.ReplayVerifiedBlock.Block148.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block148.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block148.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block148.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block148.termSlice_append 0 8 5 (by decide)]

theorem page018_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 9 = page018.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource144.source,
      EN.Certificate.ReplayResidualRows.BlockSource145.source,
      EN.Certificate.ReplayResidualRows.BlockSource146.source,
      EN.Certificate.ReplayResidualRows.BlockSource147.source,
      EN.Certificate.ReplayResidualRows.BlockSource148Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource148Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource149.source,
      EN.Certificate.ReplayResidualRows.BlockSource150.source,
      EN.Certificate.ReplayResidualRows.BlockSource151.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page018, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page018partition4,
    EN.Certificate.ReplayResidualRows.BlockSource144.source,
    EN.Certificate.ReplayResidualRows.BlockSource145.source,
    EN.Certificate.ReplayResidualRows.BlockSource146.source,
    EN.Certificate.ReplayResidualRows.BlockSource147.source,
    EN.Certificate.ReplayResidualRows.BlockSource148Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource148Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource149.source,
    EN.Certificate.ReplayResidualRows.BlockSource150.source,
    EN.Certificate.ReplayResidualRows.BlockSource151.source]

theorem page018_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page018.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page018, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block145.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block148.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page018_support : ReplayCanonicalSupport (page018.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page018, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block145.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block148.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 019 of the chunked certificate array. -/
noncomputable def page019 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block153.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block154.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block155.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block157.terms)]

theorem page019partition3 : EN.Certificate.ReplayVerifiedBlock.Block155.terms =
    EN.Certificate.ReplayVerifiedBlock.Block155.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block155.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block155.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block155.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block155.termSlice_append 0 8 2 (by decide)]

theorem page019partition5 : EN.Certificate.ReplayVerifiedBlock.Block157.terms =
    EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block157.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block157.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block157.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block157.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block157.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block157.termSlice_append 24 8 1 (by decide)]

theorem page019_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1581 13 = page019.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1581 13 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource159.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page019, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page019partition3, page019partition5,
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
    EN.Certificate.ReplayResidualRows.BlockSource159.source]

theorem page019_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page019.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page019, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block153.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block154.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block155.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block157.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page019_support : ReplayCanonicalSupport (page019.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page019, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block153.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block154.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block155.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block157.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 020 of the chunked certificate array. -/
noncomputable def page020 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block160.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block163.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block164.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block166.terms)]

theorem page020partition4 : EN.Certificate.ReplayVerifiedBlock.Block164.terms =
    EN.Certificate.ReplayVerifiedBlock.Block164.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block164.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block164.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block164.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block164.termSlice_append 0 8 2 (by decide)]

theorem page020partition6 : EN.Certificate.ReplayVerifiedBlock.Block166.terms =
    EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block166.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block166.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block166.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block166.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block166.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block166.termSlice_append 24 8 1 (by decide)]

theorem page020_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 13 = page020.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 13 = [
      EN.Certificate.ReplayResidualRows.BlockSource160.source,
      EN.Certificate.ReplayResidualRows.BlockSource161.source,
      EN.Certificate.ReplayResidualRows.BlockSource162.source,
      EN.Certificate.ReplayResidualRows.BlockSource163.source,
      EN.Certificate.ReplayResidualRows.BlockSource164Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource164Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource165.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource166Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource167.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page020, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page020partition4, page020partition6,
    EN.Certificate.ReplayResidualRows.BlockSource160.source,
    EN.Certificate.ReplayResidualRows.BlockSource161.source,
    EN.Certificate.ReplayResidualRows.BlockSource162.source,
    EN.Certificate.ReplayResidualRows.BlockSource163.source,
    EN.Certificate.ReplayResidualRows.BlockSource164Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource164Rows008Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource165.source,
    EN.Certificate.ReplayResidualRows.BlockSource166Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource166Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource166Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource166Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource166Rows032Count001.source,
    EN.Certificate.ReplayResidualRows.BlockSource167.source]

theorem page020_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page020.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page020, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block160.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block163.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block164.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block166.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page020_support : ReplayCanonicalSupport (page020.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page020, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block160.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block163.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block164.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block166.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 021 of the chunked certificate array. -/
noncomputable def page021 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block173.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block174.terms)]

theorem page021partition6 : EN.Certificate.ReplayVerifiedBlock.Block174.terms =
    EN.Certificate.ReplayVerifiedBlock.Block174.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block174.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block174.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block174.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block174.termSlice_append 0 8 5 (by decide)]

theorem page021_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1607 9 = page021.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1607 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource168.source,
      EN.Certificate.ReplayResidualRows.BlockSource169.source,
      EN.Certificate.ReplayResidualRows.BlockSource170.source,
      EN.Certificate.ReplayResidualRows.BlockSource171.source,
      EN.Certificate.ReplayResidualRows.BlockSource172.source,
      EN.Certificate.ReplayResidualRows.BlockSource173.source,
      EN.Certificate.ReplayResidualRows.BlockSource174Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource174Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource175.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page021, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page021partition6,
    EN.Certificate.ReplayResidualRows.BlockSource168.source,
    EN.Certificate.ReplayResidualRows.BlockSource169.source,
    EN.Certificate.ReplayResidualRows.BlockSource170.source,
    EN.Certificate.ReplayResidualRows.BlockSource171.source,
    EN.Certificate.ReplayResidualRows.BlockSource172.source,
    EN.Certificate.ReplayResidualRows.BlockSource173.source,
    EN.Certificate.ReplayResidualRows.BlockSource174Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource174Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource175.source]

theorem page021_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page021.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page021, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block173.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block174.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page021_support : ReplayCanonicalSupport (page021.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page021, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block173.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block174.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 022 of the chunked certificate array. -/
noncomputable def page022 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block180.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block181.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block182.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block183.terms)]

theorem page022partition6 : EN.Certificate.ReplayVerifiedBlock.Block182.terms =
    EN.Certificate.ReplayVerifiedBlock.Block182.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block182.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block182.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block182.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block182.termSlice_append 0 8 2 (by decide)]

theorem page022partition7 : EN.Certificate.ReplayVerifiedBlock.Block183.terms =
    EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block183.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block183.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block183.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block183.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block183.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block183.termSlice_append 24 8 1 (by decide)]

theorem page022_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 13 = page022.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 13 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource183Rows032Count001.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page022, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page022partition6, page022partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource183Rows032Count001.source]

theorem page022_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page022.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page022, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block180.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block181.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block182.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block183.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page022_support : ReplayCanonicalSupport (page022.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page022, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block180.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block181.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block182.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block183.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 023 of the chunked certificate array. -/
noncomputable def page023 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block189.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block190.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block191.terms)]

theorem page023partition7 : EN.Certificate.ReplayVerifiedBlock.Block191.terms =
    EN.Certificate.ReplayVerifiedBlock.Block191.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block191.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block191.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block191.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block191.termSlice_append 0 8 2 (by decide)]

theorem page023_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1629 9 = page023.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1629 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource184.source,
      EN.Certificate.ReplayResidualRows.BlockSource185.source,
      EN.Certificate.ReplayResidualRows.BlockSource186.source,
      EN.Certificate.ReplayResidualRows.BlockSource187.source,
      EN.Certificate.ReplayResidualRows.BlockSource188.source,
      EN.Certificate.ReplayResidualRows.BlockSource189.source,
      EN.Certificate.ReplayResidualRows.BlockSource190.source,
      EN.Certificate.ReplayResidualRows.BlockSource191Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource191Rows008Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page023, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page023partition7,
    EN.Certificate.ReplayResidualRows.BlockSource184.source,
    EN.Certificate.ReplayResidualRows.BlockSource185.source,
    EN.Certificate.ReplayResidualRows.BlockSource186.source,
    EN.Certificate.ReplayResidualRows.BlockSource187.source,
    EN.Certificate.ReplayResidualRows.BlockSource188.source,
    EN.Certificate.ReplayResidualRows.BlockSource189.source,
    EN.Certificate.ReplayResidualRows.BlockSource190.source,
    EN.Certificate.ReplayResidualRows.BlockSource191Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource191Rows008Count002.source]

theorem page023_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page023.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page023, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block189.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block190.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block191.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))

theorem page023_support : ReplayCanonicalSupport (page023.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page023, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block189.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block190.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block191.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))

/-- The data at page 024 of the chunked certificate array. -/
noncomputable def page024 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block192.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block194.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block196.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block198.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block199.terms)]

theorem page024partition0 : EN.Certificate.ReplayVerifiedBlock.Block192.terms =
    EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block192.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block192.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block192.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block192.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block192.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block192.termSlice_append 24 8 1 (by decide)]

theorem page024partition2 : EN.Certificate.ReplayVerifiedBlock.Block194.terms =
    EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 32 8 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block194.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block194.termSlice 0 40 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block194.termSlice_append 0 8 32 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block194.termSlice_append 8 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block194.termSlice_append 16 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block194.termSlice_append 24 8 8 (by decide)]

theorem page024partition6 : EN.Certificate.ReplayVerifiedBlock.Block198.terms =
    EN.Certificate.ReplayVerifiedBlock.Block198.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block198.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block198.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block198.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block198.termSlice_append 0 8 2 (by decide)]

theorem page024partition7 : EN.Certificate.ReplayVerifiedBlock.Block199.terms =
    EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 40 2 (by decide)))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block199.termSlice 0 42 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_append 0 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_append 8 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_append 16 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_append 24 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block199.termSlice_append 32 8 2 (by decide)]

theorem page024_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 22 = page024.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 22 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource199Rows040Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page024, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page024partition0, page024partition2, page024partition6, page024partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource199Rows040Count002.source]

theorem page024_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page024.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page024, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block192.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block194.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block196.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block198.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block199.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page024_support : ReplayCanonicalSupport (page024.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page024, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block192.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block194.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block196.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block198.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block199.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 025 of the chunked certificate array. -/
noncomputable def page025 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block204.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block207.terms)]

theorem page025partition7 : EN.Certificate.ReplayVerifiedBlock.Block207.terms =
    EN.Certificate.ReplayVerifiedBlock.Block207.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block207.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block207.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block207.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block207.termSlice_append 0 8 5 (by decide)]

theorem page025_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1660 9 = page025.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1660 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource200.source,
      EN.Certificate.ReplayResidualRows.BlockSource201.source,
      EN.Certificate.ReplayResidualRows.BlockSource202.source,
      EN.Certificate.ReplayResidualRows.BlockSource203.source,
      EN.Certificate.ReplayResidualRows.BlockSource204.source,
      EN.Certificate.ReplayResidualRows.BlockSource205.source,
      EN.Certificate.ReplayResidualRows.BlockSource206.source,
      EN.Certificate.ReplayResidualRows.BlockSource207Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource207Rows008Count005.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page025, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page025partition7,
    EN.Certificate.ReplayResidualRows.BlockSource200.source,
    EN.Certificate.ReplayResidualRows.BlockSource201.source,
    EN.Certificate.ReplayResidualRows.BlockSource202.source,
    EN.Certificate.ReplayResidualRows.BlockSource203.source,
    EN.Certificate.ReplayResidualRows.BlockSource204.source,
    EN.Certificate.ReplayResidualRows.BlockSource205.source,
    EN.Certificate.ReplayResidualRows.BlockSource206.source,
    EN.Certificate.ReplayResidualRows.BlockSource207Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource207Rows008Count005.source]

theorem page025_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page025.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page025, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block204.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block207.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page025_support : ReplayCanonicalSupport (page025.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page025, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block204.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block207.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 026 of the chunked certificate array. -/
noncomputable def page026 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block212.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block213.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block214.terms)]

theorem page026partition6 : EN.Certificate.ReplayVerifiedBlock.Block214.terms =
    EN.Certificate.ReplayVerifiedBlock.Block214.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block214.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block214.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block214.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block214.termSlice_append 0 8 2 (by decide)]

theorem page026_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 9 = page026.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource208.source,
      EN.Certificate.ReplayResidualRows.BlockSource209.source,
      EN.Certificate.ReplayResidualRows.BlockSource210.source,
      EN.Certificate.ReplayResidualRows.BlockSource211.source,
      EN.Certificate.ReplayResidualRows.BlockSource212.source,
      EN.Certificate.ReplayResidualRows.BlockSource213.source,
      EN.Certificate.ReplayResidualRows.BlockSource214Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource214Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource215.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page026, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page026partition6,
    EN.Certificate.ReplayResidualRows.BlockSource208.source,
    EN.Certificate.ReplayResidualRows.BlockSource209.source,
    EN.Certificate.ReplayResidualRows.BlockSource210.source,
    EN.Certificate.ReplayResidualRows.BlockSource211.source,
    EN.Certificate.ReplayResidualRows.BlockSource212.source,
    EN.Certificate.ReplayResidualRows.BlockSource213.source,
    EN.Certificate.ReplayResidualRows.BlockSource214Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource214Rows008Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource215.source]

theorem page026_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page026.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page026, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block212.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block213.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block214.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))

theorem page026_support : ReplayCanonicalSupport (page026.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page026, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block212.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block213.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block214.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))

/-- The data at page 027 of the chunked certificate array. -/
noncomputable def page027 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block216.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block218.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block220.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block221.terms)]

theorem page027partition0 : EN.Certificate.ReplayVerifiedBlock.Block216.terms =
    EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block216.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block216.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block216.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block216.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block216.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block216.termSlice_append 24 8 1 (by decide)]

theorem page027partition4 : EN.Certificate.ReplayVerifiedBlock.Block220.terms =
    EN.Certificate.ReplayVerifiedBlock.Block220.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block220.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block220.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block220.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block220.termSlice_append 0 8 2 (by decide)]

theorem page027partition5 : EN.Certificate.ReplayVerifiedBlock.Block221.terms =
    EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 40 2 (by decide)))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block221.termSlice 0 42 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_append 0 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_append 8 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_append 16 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_append 24 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block221.termSlice_append 32 8 2 (by decide)]

theorem page027_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1678 18 = page027.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1678 18 = [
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
  simp only [page027, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page027partition0, page027partition4, page027partition5,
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
    EN.Certificate.ReplayResidualRows.BlockSource223.source]

theorem page027_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page027.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page027, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block216.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block218.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block220.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block221.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page027_support : ReplayCanonicalSupport (page027.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page027, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block216.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block218.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block220.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block221.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 028 of the chunked certificate array. -/
noncomputable def page028 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block224.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block228.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block229.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block230.terms)]

theorem page028partition5 : EN.Certificate.ReplayVerifiedBlock.Block229.terms =
    EN.Certificate.ReplayVerifiedBlock.Block229.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block229.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block229.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block229.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block229.termSlice_append 0 8 2 (by decide)]

theorem page028partition6 : EN.Certificate.ReplayVerifiedBlock.Block230.terms =
    EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block230.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block230.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block230.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block230.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block230.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block230.termSlice_append 24 8 1 (by decide)]

theorem page028_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 13 = page028.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 13 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource231.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page028, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page028partition5, page028partition6,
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
    EN.Certificate.ReplayResidualRows.BlockSource231.source]

theorem page028_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page028.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page028, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block224.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block228.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block229.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block230.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page028_support : ReplayCanonicalSupport (page028.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page028, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block224.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block228.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block229.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block230.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 029 of the chunked certificate array. -/
noncomputable def page029 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block232.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block235.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block237.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block239.terms)]

theorem page029partition0 : EN.Certificate.ReplayVerifiedBlock.Block232.terms =
    EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 32 8 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block232.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block232.termSlice 0 40 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block232.termSlice_append 0 8 32 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block232.termSlice_append 8 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block232.termSlice_append 16 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block232.termSlice_append 24 8 8 (by decide)]

theorem page029partition7 : EN.Certificate.ReplayVerifiedBlock.Block239.terms =
    EN.Certificate.ReplayVerifiedBlock.Block239.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block239.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block239.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block239.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block239.termSlice_append 0 8 2 (by decide)]

theorem page029_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1709 13 = page029.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1709 13 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource239Rows008Count002.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page029, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page029partition0, page029partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource239Rows008Count002.source]

theorem page029_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page029.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page029, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block232.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block235.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block237.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block239.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page029_support : ReplayCanonicalSupport (page029.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page029, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block232.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block235.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block237.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block239.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 030 of the chunked certificate array. -/
noncomputable def page030 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block241.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block246.terms)]

theorem page030partition1 : EN.Certificate.ReplayVerifiedBlock.Block241.terms =
    EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block241.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block241.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block241.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block241.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block241.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block241.termSlice_append 24 8 1 (by decide)]

theorem page030_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 12 = page030.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 12 = [
      EN.Certificate.ReplayResidualRows.BlockSource240.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource241Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource242.source,
      EN.Certificate.ReplayResidualRows.BlockSource243.source,
      EN.Certificate.ReplayResidualRows.BlockSource244.source,
      EN.Certificate.ReplayResidualRows.BlockSource245.source,
      EN.Certificate.ReplayResidualRows.BlockSource246.source,
      EN.Certificate.ReplayResidualRows.BlockSource247.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page030, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page030partition1,
    EN.Certificate.ReplayResidualRows.BlockSource240.source,
    EN.Certificate.ReplayResidualRows.BlockSource241Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource241Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource241Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource241Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource241Rows032Count001.source,
    EN.Certificate.ReplayResidualRows.BlockSource242.source,
    EN.Certificate.ReplayResidualRows.BlockSource243.source,
    EN.Certificate.ReplayResidualRows.BlockSource244.source,
    EN.Certificate.ReplayResidualRows.BlockSource245.source,
    EN.Certificate.ReplayResidualRows.BlockSource246.source,
    EN.Certificate.ReplayResidualRows.BlockSource247.source]

theorem page030_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page030.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page030, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block241.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block246.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))

theorem page030_support : ReplayCanonicalSupport (page030.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page030, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block241.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block246.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))

/-- The data at page 031 of the chunked certificate array. -/
noncomputable def page031 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block249.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block252.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block253.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block254.terms)]

theorem page031partition1 : EN.Certificate.ReplayVerifiedBlock.Block249.terms =
    EN.Certificate.ReplayVerifiedBlock.Block249.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block249.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block249.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block249.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block249.termSlice_append 0 8 5 (by decide)]

theorem page031partition5 : EN.Certificate.ReplayVerifiedBlock.Block253.terms =
    EN.Certificate.ReplayVerifiedBlock.Block253.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block253.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block253.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block253.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block253.termSlice_append 0 8 2 (by decide)]

theorem page031partition6 : EN.Certificate.ReplayVerifiedBlock.Block254.terms =
    EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 40 2 (by decide)))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block254.termSlice 0 42 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_append 0 8 34 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_append 8 8 26 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_append 16 8 18 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_append 24 8 10 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block254.termSlice_append 32 8 2 (by decide)]

theorem page031_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1734 15 = page031.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1734 15 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource255.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page031, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page031partition1, page031partition5, page031partition6,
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
    EN.Certificate.ReplayResidualRows.BlockSource255.source]

theorem page031_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page031.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page031, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block249.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block252.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block253.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block254.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page031_support : ReplayCanonicalSupport (page031.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page031, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block249.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block252.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block253.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block254.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 032 of the chunked certificate array. -/
noncomputable def page032 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block257.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block260.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block261.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block263.terms)]

theorem page032partition5 : EN.Certificate.ReplayVerifiedBlock.Block261.terms =
    EN.Certificate.ReplayVerifiedBlock.Block261.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block261.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block261.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block261.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block261.termSlice_append 0 8 2 (by decide)]

theorem page032partition7 : EN.Certificate.ReplayVerifiedBlock.Block263.terms =
    EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block263.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block263.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block263.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block263.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block263.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block263.termSlice_append 24 8 1 (by decide)]

theorem page032_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 13 = page032.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 13 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource263Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource263Rows032Count001.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page032, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page032partition5, page032partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource263Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource263Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource263Rows032Count001.source]

theorem page032_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page032.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page032, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block257.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block260.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block261.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block263.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page032_support : ReplayCanonicalSupport (page032.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page032, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block257.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block260.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block261.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block263.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 033 of the chunked certificate array. -/
noncomputable def page033 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block266.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block269.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block270.terms)]

theorem page033partition6 : EN.Certificate.ReplayVerifiedBlock.Block270.terms =
    EN.Certificate.ReplayVerifiedBlock.Block270.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block270.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block270.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block270.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block270.termSlice_append 0 8 2 (by decide)]

theorem page033_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1762 9 = page033.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1762 9 = [
      EN.Certificate.ReplayResidualRows.BlockSource264.source,
      EN.Certificate.ReplayResidualRows.BlockSource265.source,
      EN.Certificate.ReplayResidualRows.BlockSource266.source,
      EN.Certificate.ReplayResidualRows.BlockSource267.source,
      EN.Certificate.ReplayResidualRows.BlockSource268.source,
      EN.Certificate.ReplayResidualRows.BlockSource269.source,
      EN.Certificate.ReplayResidualRows.BlockSource270Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource270Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource271.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page033, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one, page033partition6,
    EN.Certificate.ReplayResidualRows.BlockSource264.source,
    EN.Certificate.ReplayResidualRows.BlockSource265.source,
    EN.Certificate.ReplayResidualRows.BlockSource266.source,
    EN.Certificate.ReplayResidualRows.BlockSource267.source,
    EN.Certificate.ReplayResidualRows.BlockSource268.source,
    EN.Certificate.ReplayResidualRows.BlockSource269.source,
    EN.Certificate.ReplayResidualRows.BlockSource270Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource270Rows008Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource271.source]

theorem page033_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page033.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page033, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block266.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block269.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block270.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))

theorem page033_support : ReplayCanonicalSupport (page033.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page033, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block266.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block269.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block270.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))

/-- The data at page 034 of the chunked certificate array. -/
noncomputable def page034 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block272.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block274.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block277.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block279.terms)]

theorem page034partition0 : EN.Certificate.ReplayVerifiedBlock.Block272.terms =
    EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block272.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block272.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block272.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block272.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block272.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block272.termSlice_append 24 8 1 (by decide)]

theorem page034partition2 : EN.Certificate.ReplayVerifiedBlock.Block274.terms =
    EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 32 8 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block274.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block274.termSlice 0 40 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block274.termSlice_append 0 8 32 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block274.termSlice_append 8 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block274.termSlice_append 16 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block274.termSlice_append 24 8 8 (by decide)]

theorem page034_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 16 = page034.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 16 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource279.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page034, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page034partition0, page034partition2,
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
    EN.Certificate.ReplayResidualRows.BlockSource279.source]

theorem page034_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page034.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page034, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block272.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block274.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block277.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block279.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ))))))

theorem page034_support : ReplayCanonicalSupport (page034.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page034, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block272.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block274.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block277.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block279.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))

/-- The data at page 035 of the chunked certificate array. -/
noncomputable def page035 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block281.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block283.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block286.terms)]

theorem page035partition1 : EN.Certificate.ReplayVerifiedBlock.Block281.terms =
    EN.Certificate.ReplayVerifiedBlock.Block281.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block281.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block281.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block281.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block281.termSlice_append 0 8 2 (by decide)]

theorem page035partition3 : EN.Certificate.ReplayVerifiedBlock.Block283.terms =
    EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block283.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block283.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block283.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block283.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block283.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block283.termSlice_append 24 8 1 (by decide)]

theorem page035_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1787 13 = page035.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1787 13 = [
      EN.Certificate.ReplayResidualRows.BlockSource280.source,
      EN.Certificate.ReplayResidualRows.BlockSource281Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource281Rows008Count002.source,
      EN.Certificate.ReplayResidualRows.BlockSource282.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource283Rows032Count001.source,
      EN.Certificate.ReplayResidualRows.BlockSource284.source,
      EN.Certificate.ReplayResidualRows.BlockSource285.source,
      EN.Certificate.ReplayResidualRows.BlockSource286.source,
      EN.Certificate.ReplayResidualRows.BlockSource287.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page035, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page035partition1, page035partition3,
    EN.Certificate.ReplayResidualRows.BlockSource280.source,
    EN.Certificate.ReplayResidualRows.BlockSource281Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource281Rows008Count002.source,
    EN.Certificate.ReplayResidualRows.BlockSource282.source,
    EN.Certificate.ReplayResidualRows.BlockSource283Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource283Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource283Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource283Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource283Rows032Count001.source,
    EN.Certificate.ReplayResidualRows.BlockSource284.source,
    EN.Certificate.ReplayResidualRows.BlockSource285.source,
    EN.Certificate.ReplayResidualRows.BlockSource286.source,
    EN.Certificate.ReplayResidualRows.BlockSource287.source]

theorem page035_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page035.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page035, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block281.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block283.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block286.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))

theorem page035_support : ReplayCanonicalSupport (page035.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page035, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block281.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block283.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block286.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))

/-- The data at page 036 of the chunked certificate array. -/
noncomputable def page036 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block288.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block290.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block292.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block294.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block295.terms)]

theorem page036partition2 : EN.Certificate.ReplayVerifiedBlock.Block290.terms =
    EN.Certificate.ReplayVerifiedBlock.Block290.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block290.termSlice 8 2 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block290.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block290.termSlice 0 10 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block290.termSlice_append 0 8 2 (by decide)]

theorem page036partition4 : EN.Certificate.ReplayVerifiedBlock.Block292.terms =
    EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 32 1 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block292.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block292.termSlice 0 33 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block292.termSlice_append 0 8 25 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block292.termSlice_append 8 8 17 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block292.termSlice_append 16 8 9 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block292.termSlice_append 24 8 1 (by decide)]

theorem page036partition6 : EN.Certificate.ReplayVerifiedBlock.Block294.terms =
    EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 32 8 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block294.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block294.termSlice 0 40 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block294.termSlice_append 0 8 32 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block294.termSlice_append 8 8 24 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block294.termSlice_append 16 8 16 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block294.termSlice_append 24 8 8 (by decide)]

theorem page036_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 17 = page036.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 17 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource295.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page036, List.flatten_cons, List.nil_append, List.flatten_nil,
    List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page036partition2, page036partition4, page036partition6,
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
    EN.Certificate.ReplayResidualRows.BlockSource295.source]

theorem page036_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page036.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page036, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block288.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block290.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block292.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block294.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block295.terms_nonneg H w D hD hmax hw) (le_refl (0 :
      ℝ)))))))

theorem page036_support : ReplayCanonicalSupport (page036.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page036, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block288.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block290.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block292.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block294.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block295.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))

/-- The data at page 037 of the chunked certificate array. -/
noncomputable def page037 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block296.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block297.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block298.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block299.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block300.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block301.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block302.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block303.terms)]

theorem page037partition1 : EN.Certificate.ReplayVerifiedBlock.Block297.terms =
    EN.Certificate.ReplayVerifiedBlock.Block297.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block297.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block297.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block297.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block297.termSlice_append 0 8 5 (by decide)]

theorem page037partition2 : EN.Certificate.ReplayVerifiedBlock.Block298.terms =
    EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block298.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block298.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block298.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block298.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block298.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block298.termSlice_append 24 8 6 (by decide)]

theorem page037partition7 : EN.Certificate.ReplayVerifiedBlock.Block303.terms =
    EN.Certificate.ReplayVerifiedBlock.Block303.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block303.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block303.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block303.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block303.termSlice_append 0 8 5 (by decide)]

theorem page037_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1817 14 = page037.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1817 14 = [
      EN.Certificate.ReplayResidualRows.BlockSource296.source,
      EN.Certificate.ReplayResidualRows.BlockSource297Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource297Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource298Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource299.source,
      EN.Certificate.ReplayResidualRows.BlockSource300.source,
      EN.Certificate.ReplayResidualRows.BlockSource301.source,
      EN.Certificate.ReplayResidualRows.BlockSource302.source,
      EN.Certificate.ReplayResidualRows.BlockSource303Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource303Rows008Count005.source] := by
    calc
      windowEntries atom 1817 14 =
        windowEntries atom 1817 7 ++
          (windowEntries atom 1824 7) := by
          rw [windowEntries_append atom 1817 7 7]
      _ = _ := by
        rw [windowEntriesPageSlice 56 25 7 AssemblyComposedAtoms.page056
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 57 0 7 AssemblyComposedAtoms.page057
            (by checked_rfl) (by decide +kernel) (by decide)]
        rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page037, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page037partition1, page037partition2, page037partition7,
    EN.Certificate.ReplayResidualRows.BlockSource296.source,
    EN.Certificate.ReplayResidualRows.BlockSource297Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource297Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource298Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource298Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource298Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource298Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource298Rows032Count006.source,
    EN.Certificate.ReplayResidualRows.BlockSource299.source,
    EN.Certificate.ReplayResidualRows.BlockSource300.source,
    EN.Certificate.ReplayResidualRows.BlockSource301.source,
    EN.Certificate.ReplayResidualRows.BlockSource302.source,
    EN.Certificate.ReplayResidualRows.BlockSource303Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource303Rows008Count005.source]

theorem page037_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page037.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page037, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block296.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block297.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block298.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block299.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block300.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block301.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block302.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block303.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page037_support : ReplayCanonicalSupport (page037.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page037, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block296.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block297.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block298.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block299.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block300.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block301.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block302.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block303.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 038 of the chunked certificate array. -/
noncomputable def page038 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block304.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block305.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block306.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block307.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block308.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block309.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block310.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block311.terms)]

theorem page038partition1 : EN.Certificate.ReplayVerifiedBlock.Block305.terms =
    EN.Certificate.ReplayVerifiedBlock.Block305.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block305.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block305.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block305.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block305.termSlice_append 0 8 5 (by decide)]

theorem page038partition2 : EN.Certificate.ReplayVerifiedBlock.Block306.terms =
    EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block306.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block306.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block306.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block306.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block306.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block306.termSlice_append 24 8 6 (by decide)]

theorem page038partition4 : EN.Certificate.ReplayVerifiedBlock.Block308.terms =
    EN.Certificate.ReplayVerifiedBlock.Block308.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block308.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block308.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block308.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block308.termSlice_append 0 8 5 (by decide)]

theorem page038partition5 : EN.Certificate.ReplayVerifiedBlock.Block309.terms =
    EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block309.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block309.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block309.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block309.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block309.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block309.termSlice_append 24 8 6 (by decide)]

theorem page038partition6 : EN.Certificate.ReplayVerifiedBlock.Block310.terms =
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 64 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 72 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 80 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 88 7 (by decide)))))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block310.termSlice 0 95 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 0 8 87 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 8 8 79 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 16 8 71 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 24 8 63 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 32 8 55 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 40 8 47 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 48 8 39 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 56 8 31 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 64 8 23 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 72 8 15 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block310.termSlice_append 80 8 7 (by decide)]

theorem page038partition7 : EN.Certificate.ReplayVerifiedBlock.Block311.terms =
    EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block311.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block311.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block311.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block311.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block311.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block311.termSlice_append 24 8 6 (by decide)]

theorem page038_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 33 = page038.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 33 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource310Rows064Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows072Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows080Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource310Rows088Count007.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource311Rows032Count006.source] := by
    calc
      windowEntries atom 1831 33 =
        windowEntries atom 1831 25 ++
          (windowEntries atom 1856 8) := by
          rw [windowEntries_append atom 1831 25 8]
      _ = _ := by
        rw [windowEntriesPageSlice 57 7 25 AssemblyComposedAtoms.page057
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 58 0 8 AssemblyComposedAtoms.page058
            (by checked_rfl) (by decide +kernel) (by decide)]
        rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page038, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page038partition1, page038partition2, page038partition4, page038partition5,
      page038partition6, page038partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource310Rows064Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource310Rows072Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource310Rows080Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource310Rows088Count007.source,
    EN.Certificate.ReplayResidualRows.BlockSource311Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource311Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource311Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource311Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource311Rows032Count006.source]

theorem page038_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page038.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page038, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block304.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block305.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block306.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block307.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block308.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block309.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block310.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block311.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page038_support : ReplayCanonicalSupport (page038.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page038, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block304.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block305.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block306.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block307.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block308.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block309.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block310.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block311.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 039 of the chunked certificate array. -/
noncomputable def page039 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block312.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block313.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block314.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block315.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block316.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block317.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block318.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block319.terms)]

theorem page039partition2 : EN.Certificate.ReplayVerifiedBlock.Block314.terms =
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 48 3 (by decide))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block314.termSlice 0 51 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 0 8 43 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 8 8 35 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 16 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 24 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 32 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block314.termSlice_append 40 8 3 (by decide)]

theorem page039partition7 : EN.Certificate.ReplayVerifiedBlock.Block319.terms =
    EN.Certificate.ReplayVerifiedBlock.Block319.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block319.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block319.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block319.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block319.termSlice_append 0 8 5 (by decide)]

theorem page039_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1864 15 = page039.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1864 15 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource319Rows008Count005.source] := by
    rw [windowEntriesPageSlice 58 8 15 AssemblyComposedAtoms.page058
        (by checked_rfl) (by decide +kernel) (by decide)]
    rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page039, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page039partition2, page039partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource319Rows008Count005.source]

theorem page039_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page039.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page039, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block312.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block313.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block314.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block315.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block316.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block317.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block318.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block319.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page039_support : ReplayCanonicalSupport (page039.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page039, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block312.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block313.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block314.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block315.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block316.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block317.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block318.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block319.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 040 of the chunked certificate array. -/
noncomputable def page040 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block320.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block321.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block322.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block323.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block324.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block325.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block326.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block327.terms)]

theorem page040partition0 : EN.Certificate.ReplayVerifiedBlock.Block320.terms =
    EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block320.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block320.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block320.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block320.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block320.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block320.termSlice_append 24 8 6 (by decide)]

theorem page040partition2 : EN.Certificate.ReplayVerifiedBlock.Block322.terms =
    EN.Certificate.ReplayVerifiedBlock.Block322.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block322.termSlice 8 5 (by decide)) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block322.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block322.termSlice 0 13 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block322.termSlice_append 0 8 5 (by decide)]

theorem page040partition3 : EN.Certificate.ReplayVerifiedBlock.Block323.terms =
    EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 32 6 (by decide))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block323.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block323.termSlice 0 38 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block323.termSlice_append 0 8 30 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block323.termSlice_append 8 8 22 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block323.termSlice_append 16 8 14 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block323.termSlice_append 24 8 6 (by decide)]

theorem page040partition4 : EN.Certificate.ReplayVerifiedBlock.Block324.terms =
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 64 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 72 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 80 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 88 7 (by decide)))))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block324.termSlice 0 95 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 0 8 87 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 8 8 79 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 16 8 71 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 24 8 63 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 32 8 55 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 40 8 47 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 48 8 39 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 56 8 31 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 64 8 23 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 72 8 15 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block324.termSlice_append 80 8 7 (by decide)]

theorem page040partition6 : EN.Certificate.ReplayVerifiedBlock.Block326.terms =
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 48 3 (by decide))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block326.termSlice 0 51 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 0 8 43 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 8 8 35 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 16 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 24 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 32 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block326.termSlice_append 40 8 3 (by decide)]

theorem page040partition7 : EN.Certificate.ReplayVerifiedBlock.Block327.terms =
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 48 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 56 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 64 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 72 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 80 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 88 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 96 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 104 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 112 4 (by decide))))))))))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block327.termSlice 0 116 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 0 8 108 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 8 8 100 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 16 8 92 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 24 8 84 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 32 8 76 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 40 8 68 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 48 8 60 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 56 8 52 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 64 8 44 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 72 8 36 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 80 8 28 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 88 8 20 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 96 8 12 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block327.termSlice_append 104 8 4 (by decide)]

theorem page040_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 48 = page040.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 48 = [
      EN.Certificate.ReplayResidualRows.BlockSource320Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows008Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows016Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows024Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource320Rows032Count006.source,
      EN.Certificate.ReplayResidualRows.BlockSource321.source,
      EN.Certificate.ReplayResidualRows.BlockSource322Rows000Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource322Rows008Count005.source,
      EN.Certificate.ReplayResidualRows.BlockSource323Rows000Count008.source,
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
      EN.Certificate.ReplayResidualRows.BlockSource327Rows056Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows064Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows072Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows080Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows088Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows096Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows104Count008.source,
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.source] := by
    calc
      windowEntries atom 1879 48 =
        windowEntries atom 1879 9 ++
          (windowEntries atom 1888 32 ++
          (windowEntries atom 1920 7)) := by
          rw [windowEntries_append atom 1879 9 39,
            windowEntries_append atom 1888 32 7]
      _ = _ := by
        rw [windowEntriesPageSlice 58 23 9 AssemblyComposedAtoms.page058
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 59 0 32 AssemblyComposedAtoms.page059
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 60 0 7 AssemblyComposedAtoms.page060
            (by checked_rfl) (by decide +kernel) (by decide)]
        rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page040, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
      page040partition0, page040partition2, page040partition3, page040partition4,
      page040partition6, page040partition7,
    EN.Certificate.ReplayResidualRows.BlockSource320Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource320Rows008Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource320Rows016Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource320Rows024Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource320Rows032Count006.source,
    EN.Certificate.ReplayResidualRows.BlockSource321.source,
    EN.Certificate.ReplayResidualRows.BlockSource322Rows000Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource322Rows008Count005.source,
    EN.Certificate.ReplayResidualRows.BlockSource323Rows000Count008.source,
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
    EN.Certificate.ReplayResidualRows.BlockSource327Rows056Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows064Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows072Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows080Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows088Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows096Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows104Count008.source,
    EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.source]

theorem page040_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page040.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page040, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block320.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block321.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block322.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block323.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block324.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block325.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block326.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block327.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page040_support : ReplayCanonicalSupport (page040.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page040, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block320.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block321.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block322.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block323.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block324.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block325.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block326.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block327.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 041 of the chunked certificate array. -/
noncomputable def page041 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block328.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block329.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block330.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block331.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block332.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block333.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block334.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block335.terms)]

theorem page041partition7 : EN.Certificate.ReplayVerifiedBlock.Block335.terms =
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 0 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 8 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 16 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 24 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 32 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 40 8 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 48 3 (by decide))))))) := by
  rw [← EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_full]
  change EN.Certificate.ReplayVerifiedBlock.Block335.termSlice 0 51 (by decide) = _
  rw [EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 0 8 43 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 8 8 35 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 16 8 27 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 24 8 19 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 32 8 11 (by decide),
    EN.Certificate.ReplayVerifiedBlock.Block335.termSlice_append 40 8 3 (by decide)]

theorem page041_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1927 14 = page041.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1927 14 = [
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
      EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.source] := by
    rw [windowEntriesPageSlice 60 7 14 AssemblyComposedAtoms.page060
        (by checked_rfl) (by decide +kernel) (by decide)]
    rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page041, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, scaleReplayTerms_one, page041partition7,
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
    EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.source]

theorem page041_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page041.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page041, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block328.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block329.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block330.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block331.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block332.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block333.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block334.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block335.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page041_support : ReplayCanonicalSupport (page041.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page041, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block328.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block329.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block330.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block331.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block332.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block333.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block334.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block335.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 042 of the chunked certificate array. -/
noncomputable def page042 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block336.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block337.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block338.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block339.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block340.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block341.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block342.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block343.terms)]


theorem page042_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 8 = page042.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 8 = [
      EN.Certificate.ReplayResidualRows.BlockSource336.source,
      EN.Certificate.ReplayResidualRows.BlockSource337.source,
      EN.Certificate.ReplayResidualRows.BlockSource338.source,
      EN.Certificate.ReplayResidualRows.BlockSource339.source,
      EN.Certificate.ReplayResidualRows.BlockSource340.source,
      EN.Certificate.ReplayResidualRows.BlockSource341.source,
      EN.Certificate.ReplayResidualRows.BlockSource342.source,
      EN.Certificate.ReplayResidualRows.BlockSource343.source] := by
    rw [windowEntriesPageSlice 60 21 8 AssemblyComposedAtoms.page060
        (by checked_rfl) (by decide +kernel) (by decide)]
    rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page042, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, scaleReplayTerms_one,
    EN.Certificate.ReplayResidualRows.BlockSource336.source,
    EN.Certificate.ReplayResidualRows.BlockSource337.source,
    EN.Certificate.ReplayResidualRows.BlockSource338.source,
    EN.Certificate.ReplayResidualRows.BlockSource339.source,
    EN.Certificate.ReplayResidualRows.BlockSource340.source,
    EN.Certificate.ReplayResidualRows.BlockSource341.source,
    EN.Certificate.ReplayResidualRows.BlockSource342.source,
    EN.Certificate.ReplayResidualRows.BlockSource343.source]

theorem page042_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page042.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page042, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block336.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block337.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block338.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block339.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block340.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block341.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block342.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block343.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ)))))))))))

theorem page042_support : ReplayCanonicalSupport (page042.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page042, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block336.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block337.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block338.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block339.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block340.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block341.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block342.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block343.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp))))))))))

/-- The data at page 043 of the chunked certificate array. -/
noncomputable def page043 : List (ℚ × ReplayTerms) := [
  (1, EN.Certificate.ReplayVerifiedBlock.Block344.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block345.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block346.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block347.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block348.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block349.terms),
  (1, EN.Certificate.ReplayVerifiedBlock.Block350.terms)]


theorem page043_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1949 7 = page043.flatMap (fun
    (q, rows) => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1949 7 = [
      EN.Certificate.ReplayResidualRows.BlockSource344.source,
      EN.Certificate.ReplayResidualRows.BlockSource345.source,
      EN.Certificate.ReplayResidualRows.BlockSource346Upper.source,
      EN.Certificate.ReplayResidualRows.BlockSource347.source,
      EN.Certificate.ReplayResidualRows.BlockSource348.source,
      EN.Certificate.ReplayResidualRows.BlockSource349.source,
      EN.Certificate.ReplayResidualRows.BlockSource350.source] := by
    calc
      windowEntries atom 1949 7 =
        windowEntries atom 1949 3 ++
          (windowEntries atom 1952 4) := by
          rw [windowEntries_append atom 1949 3 4]
      _ = _ := by
        rw [windowEntriesPageSlice 60 29 3 AssemblyComposedAtoms.page060
            (by checked_rfl) (by decide +kernel) (by decide),
          windowEntriesPageSlice 61 0 4 AssemblyComposedAtoms.page061
            (by checked_rfl) (by decide +kernel) (by decide)]
        rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries]
  simp only [page043, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, scaleReplayTerms_one,
    EN.Certificate.ReplayResidualRows.BlockSource344.source,
    EN.Certificate.ReplayResidualRows.BlockSource345.source,
    EN.Certificate.ReplayResidualRows.BlockSource346Upper.source,
    EN.Certificate.ReplayResidualRows.BlockSource347.source,
    EN.Certificate.ReplayResidualRows.BlockSource348.source,
    EN.Certificate.ReplayResidualRows.BlockSource349.source,
    EN.Certificate.ReplayResidualRows.BlockSource350.source]

theorem page043_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (page043.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [page043, EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted,
    List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, one_mul] using (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block344.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block345.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block346.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block347.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block348.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block349.terms_nonneg H w D hD hmax hw) (add_nonneg
      (EN.Certificate.ReplayVerifiedBlock.Block350.terms_nonneg H w D hD hmax hw) ((le_refl (0 :
      ℝ))))))))))

theorem page043_support : ReplayCanonicalSupport (page043.flatMap (fun (q, rows) =>
    scaleReplayTerms q rows)) := by
  simpa only [page043, List.flatMap_cons, List.flatMap_nil, scaleReplayTerms_one,
    List.append_nil, List.append_assoc] using
    (EN.Certificate.ReplayCertifiedSupport.Block344.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block345.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block346.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block347.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block348.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block349.canonical.append
      (EN.Certificate.ReplayCertifiedSupport.Block350.canonical.append
      (ReplayCanonicalSupport.of_rows [] (by simp)))))))))

/-- Page 000 of the coefficient contribution for group 00. -/
noncomputable def group00Part000 : List (ℚ × ReplayTerms) := page000 ++ page001

theorem group00Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 44 =
    group00Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 44 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 19 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1160 25 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 19 25, page000_source,
      page001_source, group00Part000, List.flatMap_append]

theorem group00Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part000, List.map_append, List.sum_append] using
    add_nonneg (page000_eval H w D hD hmax hw) (page001_eval H w D hD hmax hw)

theorem group00Part000_support : ReplayCanonicalSupport (group00Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part000, List.flatMap_append]
  exact page000_support.append page001_support

/-- Page 001 of the coefficient contribution for group 00. -/
noncomputable def group00Part001 : List (ℚ × ReplayTerms) := page002 ++ page003

theorem group00Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 129 =
    group00Part001.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 129 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1249 65 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 64 65, page002_source,
      page003_source, group00Part001, List.flatMap_append]

theorem group00Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part001.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part001, List.map_append, List.sum_append] using
    add_nonneg (page002_eval H w D hD hmax hw) (page003_eval H w D hD hmax hw)

theorem group00Part001_support : ReplayCanonicalSupport (group00Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part001, List.flatMap_append]
  exact page002_support.append page003_support

/-- Page 002 of the coefficient contribution for group 00. -/
noncomputable def group00Part002 : List (ℚ × ReplayTerms) := page004 ++ page005

theorem group00Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 43 =
    group00Part002.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 43 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1346 11 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 32 11, page004_source,
      page005_source, group00Part002, List.flatMap_append]

theorem group00Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part002.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part002, List.map_append, List.sum_append] using
    add_nonneg (page004_eval H w D hD hmax hw) (page005_eval H w D hD hmax hw)

theorem group00Part002_support : ReplayCanonicalSupport (group00Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part002, List.flatMap_append]
  exact page004_support.append page005_support

/-- Page 003 of the coefficient contribution for group 00. -/
noncomputable def group00Part003 : List (ℚ × ReplayTerms) := page006 ++ page007

theorem group00Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 51 =
    group00Part003.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 51 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 27 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1384 24 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 27 24, page006_source,
      page007_source, group00Part003, List.flatMap_append]

theorem group00Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part003.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part003, List.map_append, List.sum_append] using
    add_nonneg (page006_eval H w D hD hmax hw) (page007_eval H w D hD hmax hw)

theorem group00Part003_support : ReplayCanonicalSupport (group00Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part003, List.flatMap_append]
  exact page006_support.append page007_support

/-- Page 004 of the coefficient contribution for group 00. -/
noncomputable def group00Part004 : List (ℚ × ReplayTerms) := page008 ++ page009

theorem group00Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 45 =
    group00Part004.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 45 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1424 29 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 16 29, page008_source,
      page009_source, group00Part004, List.flatMap_append]

theorem group00Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part004.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part004, List.map_append, List.sum_append] using
    add_nonneg (page008_eval H w D hD hmax hw) (page009_eval H w D hD hmax hw)

theorem group00Part004_support : ReplayCanonicalSupport (group00Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part004, List.flatMap_append]
  exact page008_support.append page009_support

/-- Page 005 of the coefficient contribution for group 00. -/
noncomputable def group00Part005 : List (ℚ × ReplayTerms) := page010 ++ page011

theorem group00Part005_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 48 =
    group00Part005.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 48 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 11 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1464 37 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 11 37, page010_source,
      page011_source, group00Part005, List.flatMap_append]

theorem group00Part005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part005.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part005, List.map_append, List.sum_append] using
    add_nonneg (page010_eval H w D hD hmax hw) (page011_eval H w D hD hmax hw)

theorem group00Part005_support : ReplayCanonicalSupport (group00Part005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part005, List.flatMap_append]
  exact page010_support.append page011_support

/-- Page 006 of the coefficient contribution for group 00. -/
noncomputable def group00Part006 : List (ℚ × ReplayTerms) := page012 ++ page013

theorem group00Part006_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 32 =
    group00Part006.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 14 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1515 18 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 14 18, page012_source,
      page013_source, group00Part006, List.flatMap_append]

theorem group00Part006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part006.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part006, List.map_append, List.sum_append] using
    add_nonneg (page012_eval H w D hD hmax hw) (page013_eval H w D hD hmax hw)

theorem group00Part006_support : ReplayCanonicalSupport (group00Part006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part006, List.flatMap_append]
  exact page012_support.append page013_support

/-- Page 007 of the coefficient contribution for group 00. -/
noncomputable def group00Part007 : List (ℚ × ReplayTerms) := page014 ++ page015

theorem group00Part007_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 17 =
    group00Part007.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 17 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 8 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1541 9 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 8 9, page014_source,
      page015_source, group00Part007, List.flatMap_append]

theorem group00Part007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part007.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part007, List.map_append, List.sum_append] using
    add_nonneg (page014_eval H w D hD hmax hw) (page015_eval H w D hD hmax hw)

theorem group00Part007_support : ReplayCanonicalSupport (group00Part007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part007, List.flatMap_append]
  exact page014_support.append page015_support

/-- Page 008 of the coefficient contribution for group 00. -/
noncomputable def group00Part008 : List (ℚ × ReplayTerms) := page016 ++ page017

theorem group00Part008_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 22 =
    group00Part008.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 22 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 9 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1559 13 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 9 13, page016_source,
      page017_source, group00Part008, List.flatMap_append]

theorem group00Part008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part008.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part008, List.map_append, List.sum_append] using
    add_nonneg (page016_eval H w D hD hmax hw) (page017_eval H w D hD hmax hw)

theorem group00Part008_support : ReplayCanonicalSupport (group00Part008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part008, List.flatMap_append]
  exact page016_support.append page017_support

/-- Page 009 of the coefficient contribution for group 00. -/
noncomputable def group00Part009 : List (ℚ × ReplayTerms) := page018 ++ page019

theorem group00Part009_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 22 =
    group00Part009.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 22 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 9 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1581 13 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 9 13, page018_source,
      page019_source, group00Part009, List.flatMap_append]

theorem group00Part009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part009.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part009, List.map_append, List.sum_append] using
    add_nonneg (page018_eval H w D hD hmax hw) (page019_eval H w D hD hmax hw)

theorem group00Part009_support : ReplayCanonicalSupport (group00Part009.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part009, List.flatMap_append]
  exact page018_support.append page019_support

/-- Page 010 of the coefficient contribution for group 00. -/
noncomputable def group00Part010 : List (ℚ × ReplayTerms) := page020 ++ page021

theorem group00Part010_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 22 =
    group00Part010.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 22 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 13 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1607 9 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 13 9, page020_source,
      page021_source, group00Part010, List.flatMap_append]

theorem group00Part010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part010.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part010, List.map_append, List.sum_append] using
    add_nonneg (page020_eval H w D hD hmax hw) (page021_eval H w D hD hmax hw)

theorem group00Part010_support : ReplayCanonicalSupport (group00Part010.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part010, List.flatMap_append]
  exact page020_support.append page021_support

/-- Page 011 of the coefficient contribution for group 00. -/
noncomputable def group00Part011 : List (ℚ × ReplayTerms) := page022 ++ page023

theorem group00Part011_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 22 =
    group00Part011.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 22 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 13 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1629 9 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 13 9, page022_source,
      page023_source, group00Part011, List.flatMap_append]

theorem group00Part011_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part011.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part011, List.map_append, List.sum_append] using
    add_nonneg (page022_eval H w D hD hmax hw) (page023_eval H w D hD hmax hw)

theorem group00Part011_support : ReplayCanonicalSupport (group00Part011.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part011, List.flatMap_append]
  exact page022_support.append page023_support

/-- Page 012 of the coefficient contribution for group 00. -/
noncomputable def group00Part012 : List (ℚ × ReplayTerms) := page024 ++ page025

theorem group00Part012_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 31 =
    group00Part012.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 31 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 22 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1660 9 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 22 9, page024_source,
      page025_source, group00Part012, List.flatMap_append]

theorem group00Part012_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part012.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part012, List.map_append, List.sum_append] using
    add_nonneg (page024_eval H w D hD hmax hw) (page025_eval H w D hD hmax hw)

theorem group00Part012_support : ReplayCanonicalSupport (group00Part012.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part012, List.flatMap_append]
  exact page024_support.append page025_support

/-- Page 013 of the coefficient contribution for group 00. -/
noncomputable def group00Part013 : List (ℚ × ReplayTerms) := page026 ++ page027

theorem group00Part013_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 27 =
    group00Part013.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 27 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 9 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1678 18 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 9 18, page026_source,
      page027_source, group00Part013, List.flatMap_append]

theorem group00Part013_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part013.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part013, List.map_append, List.sum_append] using
    add_nonneg (page026_eval H w D hD hmax hw) (page027_eval H w D hD hmax hw)

theorem group00Part013_support : ReplayCanonicalSupport (group00Part013.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part013, List.flatMap_append]
  exact page026_support.append page027_support

/-- Page 014 of the coefficient contribution for group 00. -/
noncomputable def group00Part014 : List (ℚ × ReplayTerms) := page028 ++ page029

theorem group00Part014_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 26 =
    group00Part014.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 26 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 13 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1709 13 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 13 13, page028_source,
      page029_source, group00Part014, List.flatMap_append]

theorem group00Part014_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part014.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part014, List.map_append, List.sum_append] using
    add_nonneg (page028_eval H w D hD hmax hw) (page029_eval H w D hD hmax hw)

theorem group00Part014_support : ReplayCanonicalSupport (group00Part014.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part014, List.flatMap_append]
  exact page028_support.append page029_support

/-- Page 015 of the coefficient contribution for group 00. -/
noncomputable def group00Part015 : List (ℚ × ReplayTerms) := page030 ++ page031

theorem group00Part015_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 27 =
    group00Part015.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 27 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 12 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1734 15 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 12 15, page030_source,
      page031_source, group00Part015, List.flatMap_append]

theorem group00Part015_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part015.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part015, List.map_append, List.sum_append] using
    add_nonneg (page030_eval H w D hD hmax hw) (page031_eval H w D hD hmax hw)

theorem group00Part015_support : ReplayCanonicalSupport (group00Part015.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part015, List.flatMap_append]
  exact page030_support.append page031_support

/-- Page 016 of the coefficient contribution for group 00. -/
noncomputable def group00Part016 : List (ℚ × ReplayTerms) := page032 ++ page033

theorem group00Part016_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 22 =
    group00Part016.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 22 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 13 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1762 9 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 13 9, page032_source,
      page033_source, group00Part016, List.flatMap_append]

theorem group00Part016_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part016.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part016, List.map_append, List.sum_append] using
    add_nonneg (page032_eval H w D hD hmax hw) (page033_eval H w D hD hmax hw)

theorem group00Part016_support : ReplayCanonicalSupport (group00Part016.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part016, List.flatMap_append]
  exact page032_support.append page033_support

/-- Page 017 of the coefficient contribution for group 00. -/
noncomputable def group00Part017 : List (ℚ × ReplayTerms) := page034 ++ page035

theorem group00Part017_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 29 =
    group00Part017.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 29 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1787 13 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 16 13, page034_source,
      page035_source, group00Part017, List.flatMap_append]

theorem group00Part017_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part017.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part017, List.map_append, List.sum_append] using
    add_nonneg (page034_eval H w D hD hmax hw) (page035_eval H w D hD hmax hw)

theorem group00Part017_support : ReplayCanonicalSupport (group00Part017.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part017, List.flatMap_append]
  exact page034_support.append page035_support

/-- Page 018 of the coefficient contribution for group 00. -/
noncomputable def group00Part018 : List (ℚ × ReplayTerms) := page036 ++ page037

theorem group00Part018_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 31 =
    group00Part018.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 31 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 17 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1817 14 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 17 14, page036_source,
      page037_source, group00Part018, List.flatMap_append]

theorem group00Part018_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part018.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part018, List.map_append, List.sum_append] using
    add_nonneg (page036_eval H w D hD hmax hw) (page037_eval H w D hD hmax hw)

theorem group00Part018_support : ReplayCanonicalSupport (group00Part018.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part018, List.flatMap_append]
  exact page036_support.append page037_support

/-- Page 019 of the coefficient contribution for group 00. -/
noncomputable def group00Part019 : List (ℚ × ReplayTerms) := page038 ++ page039

theorem group00Part019_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 48 =
    group00Part019.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 48 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 33 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1864 15 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 33 15, page038_source,
      page039_source, group00Part019, List.flatMap_append]

theorem group00Part019_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part019.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part019, List.map_append, List.sum_append] using
    add_nonneg (page038_eval H w D hD hmax hw) (page039_eval H w D hD hmax hw)

theorem group00Part019_support : ReplayCanonicalSupport (group00Part019.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part019, List.flatMap_append]
  exact page038_support.append page039_support

/-- Page 020 of the coefficient contribution for group 00. -/
noncomputable def group00Part020 : List (ℚ × ReplayTerms) := page040 ++ page041

theorem group00Part020_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 62 =
    group00Part020.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 62 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 48 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1927 14 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 48 14, page040_source,
      page041_source, group00Part020, List.flatMap_append]

theorem group00Part020_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part020.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part020, List.map_append, List.sum_append] using
    add_nonneg (page040_eval H w D hD hmax hw) (page041_eval H w D hD hmax hw)

theorem group00Part020_support : ReplayCanonicalSupport (group00Part020.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part020, List.flatMap_append]
  exact page040_support.append page041_support

/-- Page 021 of the coefficient contribution for group 00. -/
noncomputable def group00Part021 : List (ℚ × ReplayTerms) := page042 ++ page043

theorem group00Part021_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 15 =
    group00Part021.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 15 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 8 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1949 7 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 8 7, page042_source,
      page043_source, group00Part021, List.flatMap_append]

theorem group00Part021_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group00Part021.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group00Part021, List.map_append, List.sum_append] using
    add_nonneg (page042_eval H w D hD hmax hw) (page043_eval H w D hD hmax hw)

theorem group00Part021_support : ReplayCanonicalSupport (group00Part021.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group00Part021, List.flatMap_append]
  exact page042_support.append page043_support

/-- Page 000 of the coefficient contribution for group 01. -/
noncomputable def group01Part000 : List (ℚ × ReplayTerms) := group00Part000 ++ group00Part001

theorem group01Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 173 =
    group01Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 173 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 44 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1185 129 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 44 129,
      group00Part000_source, group00Part001_source, group01Part000, List.flatMap_append]

theorem group01Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part000, List.map_append, List.sum_append] using
    add_nonneg (group00Part000_eval H w D hD hmax hw) (group00Part001_eval H w D hD hmax hw)

theorem group01Part000_support : ReplayCanonicalSupport (group01Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part000, List.flatMap_append]
  exact group00Part000_support.append group00Part001_support

/-- Page 001 of the coefficient contribution for group 01. -/
noncomputable def group01Part001 : List (ℚ × ReplayTerms) := group00Part002 ++ group00Part003

theorem group01Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 94 =
    group01Part001.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 94 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 43 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1357 51 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 43 51,
      group00Part002_source, group00Part003_source, group01Part001, List.flatMap_append]

theorem group01Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part001.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part001, List.map_append, List.sum_append] using
    add_nonneg (group00Part002_eval H w D hD hmax hw) (group00Part003_eval H w D hD hmax hw)

theorem group01Part001_support : ReplayCanonicalSupport (group01Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part001, List.flatMap_append]
  exact group00Part002_support.append group00Part003_support

/-- Page 002 of the coefficient contribution for group 01. -/
noncomputable def group01Part002 : List (ℚ × ReplayTerms) := group00Part004 ++ group00Part005

theorem group01Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 93 =
    group01Part002.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 93 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 45 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1453 48 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 45 48,
      group00Part004_source, group00Part005_source, group01Part002, List.flatMap_append]

theorem group01Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part002.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part002, List.map_append, List.sum_append] using
    add_nonneg (group00Part004_eval H w D hD hmax hw) (group00Part005_eval H w D hD hmax hw)

theorem group01Part002_support : ReplayCanonicalSupport (group01Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part002, List.flatMap_append]
  exact group00Part004_support.append group00Part005_support

/-- Page 003 of the coefficient contribution for group 01. -/
noncomputable def group01Part003 : List (ℚ × ReplayTerms) := group00Part006 ++ group00Part007

theorem group01Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 49 =
    group01Part003.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 49 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1533 17 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 32 17,
      group00Part006_source, group00Part007_source, group01Part003, List.flatMap_append]

theorem group01Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part003.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part003, List.map_append, List.sum_append] using
    add_nonneg (group00Part006_eval H w D hD hmax hw) (group00Part007_eval H w D hD hmax hw)

theorem group01Part003_support : ReplayCanonicalSupport (group01Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part003, List.flatMap_append]
  exact group00Part006_support.append group00Part007_support

/-- Page 004 of the coefficient contribution for group 01. -/
noncomputable def group01Part004 : List (ℚ × ReplayTerms) := group00Part008 ++ group00Part009

theorem group01Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 44 =
    group01Part004.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 44 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 22 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1572 22 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 22 22,
      group00Part008_source, group00Part009_source, group01Part004, List.flatMap_append]

theorem group01Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part004.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part004, List.map_append, List.sum_append] using
    add_nonneg (group00Part008_eval H w D hD hmax hw) (group00Part009_eval H w D hD hmax hw)

theorem group01Part004_support : ReplayCanonicalSupport (group01Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part004, List.flatMap_append]
  exact group00Part008_support.append group00Part009_support

/-- Page 005 of the coefficient contribution for group 01. -/
noncomputable def group01Part005 : List (ℚ × ReplayTerms) := group00Part010 ++ group00Part011

theorem group01Part005_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 44 =
    group01Part005.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 44 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 22 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1616 22 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 22 22,
      group00Part010_source, group00Part011_source, group01Part005, List.flatMap_append]

theorem group01Part005_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part005.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part005, List.map_append, List.sum_append] using
    add_nonneg (group00Part010_eval H w D hD hmax hw) (group00Part011_eval H w D hD hmax hw)

theorem group01Part005_support : ReplayCanonicalSupport (group01Part005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part005, List.flatMap_append]
  exact group00Part010_support.append group00Part011_support

/-- Page 006 of the coefficient contribution for group 01. -/
noncomputable def group01Part006 : List (ℚ × ReplayTerms) := group00Part012 ++ group00Part013

theorem group01Part006_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 58 =
    group01Part006.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 58 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 31 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1669 27 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 31 27,
      group00Part012_source, group00Part013_source, group01Part006, List.flatMap_append]

theorem group01Part006_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part006.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part006, List.map_append, List.sum_append] using
    add_nonneg (group00Part012_eval H w D hD hmax hw) (group00Part013_eval H w D hD hmax hw)

theorem group01Part006_support : ReplayCanonicalSupport (group01Part006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part006, List.flatMap_append]
  exact group00Part012_support.append group00Part013_support

/-- Page 007 of the coefficient contribution for group 01. -/
noncomputable def group01Part007 : List (ℚ × ReplayTerms) := group00Part014 ++ group00Part015

theorem group01Part007_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 53 =
    group01Part007.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 53 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 26 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1722 27 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 26 27,
      group00Part014_source, group00Part015_source, group01Part007, List.flatMap_append]

theorem group01Part007_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part007.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part007, List.map_append, List.sum_append] using
    add_nonneg (group00Part014_eval H w D hD hmax hw) (group00Part015_eval H w D hD hmax hw)

theorem group01Part007_support : ReplayCanonicalSupport (group01Part007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part007, List.flatMap_append]
  exact group00Part014_support.append group00Part015_support

/-- Page 008 of the coefficient contribution for group 01. -/
noncomputable def group01Part008 : List (ℚ × ReplayTerms) := group00Part016 ++ group00Part017

theorem group01Part008_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 51 =
    group01Part008.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 51 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 22 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1771 29 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 22 29,
      group00Part016_source, group00Part017_source, group01Part008, List.flatMap_append]

theorem group01Part008_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part008.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part008, List.map_append, List.sum_append] using
    add_nonneg (group00Part016_eval H w D hD hmax hw) (group00Part017_eval H w D hD hmax hw)

theorem group01Part008_support : ReplayCanonicalSupport (group01Part008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part008, List.flatMap_append]
  exact group00Part016_support.append group00Part017_support

/-- Page 009 of the coefficient contribution for group 01. -/
noncomputable def group01Part009 : List (ℚ × ReplayTerms) := group00Part018 ++ group00Part019

theorem group01Part009_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 79 =
    group01Part009.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 79 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 31 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1831 48 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 31 48,
      group00Part018_source, group00Part019_source, group01Part009, List.flatMap_append]

theorem group01Part009_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part009.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part009, List.map_append, List.sum_append] using
    add_nonneg (group00Part018_eval H w D hD hmax hw) (group00Part019_eval H w D hD hmax hw)

theorem group01Part009_support : ReplayCanonicalSupport (group01Part009.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part009, List.flatMap_append]
  exact group00Part018_support.append group00Part019_support

/-- Page 010 of the coefficient contribution for group 01. -/
noncomputable def group01Part010 : List (ℚ × ReplayTerms) := group00Part020 ++ group00Part021

theorem group01Part010_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 77 =
    group01Part010.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 77 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 62 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1941 15 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 62 15,
      group00Part020_source, group00Part021_source, group01Part010, List.flatMap_append]

theorem group01Part010_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group01Part010.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group01Part010, List.map_append, List.sum_append] using
    add_nonneg (group00Part020_eval H w D hD hmax hw) (group00Part021_eval H w D hD hmax hw)

theorem group01Part010_support : ReplayCanonicalSupport (group01Part010.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group01Part010, List.flatMap_append]
  exact group00Part020_support.append group00Part021_support

/-- Page 000 of the coefficient contribution for group 02. -/
noncomputable def group02Part000 : List (ℚ × ReplayTerms) := group01Part000 ++ group01Part001

theorem group02Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 267 =
    group02Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 267 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 173 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1314 94 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 173 94,
      group01Part000_source, group01Part001_source, group02Part000, List.flatMap_append]

theorem group02Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group02Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group02Part000, List.map_append, List.sum_append] using
    add_nonneg (group01Part000_eval H w D hD hmax hw) (group01Part001_eval H w D hD hmax hw)

theorem group02Part000_support : ReplayCanonicalSupport (group02Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part000, List.flatMap_append]
  exact group01Part000_support.append group01Part001_support

/-- Page 001 of the coefficient contribution for group 02. -/
noncomputable def group02Part001 : List (ℚ × ReplayTerms) := group01Part002 ++ group01Part003

theorem group02Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 142 =
    group02Part001.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 142 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 93 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1501 49 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 93 49,
      group01Part002_source, group01Part003_source, group02Part001, List.flatMap_append]

theorem group02Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group02Part001.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group02Part001, List.map_append, List.sum_append] using
    add_nonneg (group01Part002_eval H w D hD hmax hw) (group01Part003_eval H w D hD hmax hw)

theorem group02Part001_support : ReplayCanonicalSupport (group02Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part001, List.flatMap_append]
  exact group01Part002_support.append group01Part003_support

/-- Page 002 of the coefficient contribution for group 02. -/
noncomputable def group02Part002 : List (ℚ × ReplayTerms) := group01Part004 ++ group01Part005

theorem group02Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 88 =
    group02Part002.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 88 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 44 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1594 44 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 44 44,
      group01Part004_source, group01Part005_source, group02Part002, List.flatMap_append]

theorem group02Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group02Part002.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group02Part002, List.map_append, List.sum_append] using
    add_nonneg (group01Part004_eval H w D hD hmax hw) (group01Part005_eval H w D hD hmax hw)

theorem group02Part002_support : ReplayCanonicalSupport (group02Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part002, List.flatMap_append]
  exact group01Part004_support.append group01Part005_support

/-- Page 003 of the coefficient contribution for group 02. -/
noncomputable def group02Part003 : List (ℚ × ReplayTerms) := group01Part006 ++ group01Part007

theorem group02Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 111 =
    group02Part003.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 111 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 58 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1696 53 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 58 53,
      group01Part006_source, group01Part007_source, group02Part003, List.flatMap_append]

theorem group02Part003_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group02Part003.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group02Part003, List.map_append, List.sum_append] using
    add_nonneg (group01Part006_eval H w D hD hmax hw) (group01Part007_eval H w D hD hmax hw)

theorem group02Part003_support : ReplayCanonicalSupport (group02Part003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part003, List.flatMap_append]
  exact group01Part006_support.append group01Part007_support

/-- Page 004 of the coefficient contribution for group 02. -/
noncomputable def group02Part004 : List (ℚ × ReplayTerms) := group01Part008 ++ group01Part009

theorem group02Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 130 =
    group02Part004.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 130 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 51 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1800 79 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 51 79,
      group01Part008_source, group01Part009_source, group02Part004, List.flatMap_append]

theorem group02Part004_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group02Part004.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group02Part004, List.map_append, List.sum_append] using
    add_nonneg (group01Part008_eval H w D hD hmax hw) (group01Part009_eval H w D hD hmax hw)

theorem group02Part004_support : ReplayCanonicalSupport (group02Part004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group02Part004, List.flatMap_append]
  exact group01Part008_support.append group01Part009_support

/-- Page 000 of the coefficient contribution for group 03. -/
noncomputable def group03Part000 : List (ℚ × ReplayTerms) := group02Part000 ++ group02Part001

theorem group03Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 409 =
    group03Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 409 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 267 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1408 142 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 267 142,
      group02Part000_source, group02Part001_source, group03Part000, List.flatMap_append]

theorem group03Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group03Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group03Part000, List.map_append, List.sum_append] using
    add_nonneg (group02Part000_eval H w D hD hmax hw) (group02Part001_eval H w D hD hmax hw)

theorem group03Part000_support : ReplayCanonicalSupport (group03Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part000, List.flatMap_append]
  exact group02Part000_support.append group02Part001_support

/-- Page 001 of the coefficient contribution for group 03. -/
noncomputable def group03Part001 : List (ℚ × ReplayTerms) := group02Part002 ++ group02Part003

theorem group03Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 199 =
    group03Part001.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 199 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 88 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1638 111 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 88 111,
      group02Part002_source, group02Part003_source, group03Part001, List.flatMap_append]

theorem group03Part001_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group03Part001.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group03Part001, List.map_append, List.sum_append] using
    add_nonneg (group02Part002_eval H w D hD hmax hw) (group02Part003_eval H w D hD hmax hw)

theorem group03Part001_support : ReplayCanonicalSupport (group03Part001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part001, List.flatMap_append]
  exact group02Part002_support.append group02Part003_support

/-- Page 002 of the coefficient contribution for group 03. -/
noncomputable def group03Part002 : List (ℚ × ReplayTerms) := group02Part004 ++ group01Part010

theorem group03Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 207 =
    group03Part002.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 207 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 130 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1879 77 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 130 77,
      group02Part004_source, group01Part010_source, group03Part002, List.flatMap_append]

theorem group03Part002_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group03Part002.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group03Part002, List.map_append, List.sum_append] using
    add_nonneg (group02Part004_eval H w D hD hmax hw) (group01Part010_eval H w D hD hmax hw)

theorem group03Part002_support : ReplayCanonicalSupport (group03Part002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group03Part002, List.flatMap_append]
  exact group02Part004_support.append group01Part010_support

/-- Page 000 of the coefficient contribution for group 04. -/
noncomputable def group04Part000 : List (ℚ × ReplayTerms) := group03Part000 ++ group03Part001

theorem group04Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 608 =
    group04Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 608 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 409 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1550 199 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 409 199,
      group03Part000_source, group03Part001_source, group04Part000, List.flatMap_append]

theorem group04Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group04Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group04Part000, List.map_append, List.sum_append] using
    add_nonneg (group03Part000_eval H w D hD hmax hw) (group03Part001_eval H w D hD hmax hw)

theorem group04Part000_support : ReplayCanonicalSupport (group04Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group04Part000, List.flatMap_append]
  exact group03Part000_support.append group03Part001_support

/-- Page 000 of the coefficient contribution for group 05. -/
noncomputable def group05Part000 : List (ℚ × ReplayTerms) := group04Part000 ++ group03Part002

theorem group05Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 815 =
    group05Part000.flatMap (fun (q, rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 815 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 608 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1749 207 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 608 207,
      group04Part000_source, group03Part002_source, group05Part000, List.flatMap_append]

theorem group05Part000_eval {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax :
      H.maxDegree ≤ D) (hw : w ≠ 0) : 0 ≤ (group05Part000.map
      (EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.evalWeighted H w D)).sum := by
  simpa only [group05Part000, List.map_append, List.sum_append] using
    add_nonneg (group04Part000_eval H w D hD hmax hw) (group03Part002_eval H w D hD hmax hw)

theorem group05Part000_support : ReplayCanonicalSupport (group05Part000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows)) := by
  rw [group05Part000, List.flatMap_append]
  exact group04Part000_support.append group03Part002_support

/-- Exactly the 207 flag lists in Section 3. The zero contributions have
already been removed before the nonnegativity and support arguments. -/
theorem active_list_count : group05Part000.length = 207 := by decide +kernel

end EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks
end
end

/- EN.Certificate.ReplayResidualRows.AssemblyComposed -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposed


universe u

/-- The assembled weighted rows from the degree-transfer component. -/
noncomputable def degree :=
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group06Part000
/-- The assembled weighted rows from the checked square and gluing blocks. -/
noncomputable def blocks := EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks.group05Part000

theorem source_eq : EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source =
    combinedReplayTerms ReplayLoss.allTerms degree blocks := by
  have hObjective : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1 = ReplayLoss.allTerms := by
    rw [EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_one]
    rfl
  rw [EN.Certificate.ReplayResidualRows.AssemblyComposedSource.root_eq, show
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1956 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1141 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1141 815 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1141 815,
    show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1141 =
      EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1 ++
      EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1140 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 0 1 1140, hObjective,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegree.group06Part000_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks.group05Part000_source]
  rfl

theorem source_canonical : ReplayCanonicalSupport
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source := by
  rw [source_eq, combinedReplayTerms]
  exact (EN.Certificate.ReplayCertifiedSupport.Objective.canonical.append
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group06Part000_support).append
    EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks.group05Part000_support

theorem mainInequality_of_residual
    (residual : ReplayTerms)
    (hcoeff : ReplayCoefficientsEq
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source residual)
    (hcover : ∀ K : Pattern, serialize K ∈ residual.map Prod.fst)
    (hsigns : replayResidualOK ReplayPentagon.isPentagon residual = true) : MainInequality.{u} := by
  refine mainInequality_of_stagedMerge_support ReplayLoss.allTerms degree blocks residual
    hcover (source_eq ▸ hcoeff) hsigns ?_ ?_ ?_
  · intro V _ _ H _ w D hw
    rw [evaluate_replayCoefficientsEq (replayCoefficientsEq_collect (fun _ _ => true) _ _ rfl)]
    exact ReplayLoss.objectiveValue H w D hw
  · intro V _ _ H _ w D hD
    exact EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group06Part000_eval H w D hD
  · intro V _ _ H _ w D hD hmax hw
    exact EN.Certificate.ReplayResidualRows.AssemblyComposedBlocks.group05Part000_eval H w D hD
      hmax hw

/-- Assemble a residual whose zero coefficients were omitted. -/
theorem mainInequality_of_sparseResidual
    (residual : ReplayTerms)
    (hcoeff : ReplayCoefficientsEq
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source residual)
    (hcanonical : ReplayCanonicalSupport residual)
    (hd : ((nonzeroReplayRows residual).map Prod.fst).Nodup)
    (hn : (nonzeroReplayRows residual).length = 47644)
    (hs : replayResidualOK ReplayPentagon.isPentagon (nonzeroReplayRows residual) = true) :
    MainInequality.{u} := by
  obtain ⟨rows, he, hc, hsigns⟩ := replaySparseResidual_certificate residual hcanonical hd hn hs
  exact mainInequality_of_residual rows (hcoeff.trans he) hc hsigns

end EN.Certificate.ReplayResidualRows.AssemblyComposed
end
end
