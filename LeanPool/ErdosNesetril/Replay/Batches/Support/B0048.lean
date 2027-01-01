/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0192
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0196

public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0200
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0204

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.Support.B0048 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12288

open EN.Certificate.ReplayDegreeRows.Rows12288

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12288
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12304

open EN.Certificate.ReplayDegreeRows.Rows12304

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12304
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12320

open EN.Certificate.ReplayDegreeRows.Rows12320

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12320
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12336

open EN.Certificate.ReplayDegreeRows.Rows12336

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 3 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12336
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12352

open EN.Certificate.ReplayDegreeRows.Rows12352

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12352
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12368

open EN.Certificate.ReplayDegreeRows.Rows12368

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12368
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12384

open EN.Certificate.ReplayDegreeRows.Rows12384

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12384
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12400

open EN.Certificate.ReplayDegreeRows.Rows12400

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12400
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12416

open EN.Certificate.ReplayDegreeRows.Rows12416

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12416
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12432

open EN.Certificate.ReplayDegreeRows.Rows12432

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12432
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12448

open EN.Certificate.ReplayDegreeRows.Rows12448

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12448
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12464

open EN.Certificate.ReplayDegreeRows.Rows12464

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12464
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12480

open EN.Certificate.ReplayDegreeRows.Rows12480

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12480
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12496

open EN.Certificate.ReplayDegreeRows.Rows12496

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12496
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12512

open EN.Certificate.ReplayDegreeRows.Rows12512

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12512
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12528

open EN.Certificate.ReplayDegreeRows.Rows12528

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12528
end
end

/- ENReplay.Batches.Support.B0049 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12544

open EN.Certificate.ReplayDegreeRows.Rows12544

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12544
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12560

open EN.Certificate.ReplayDegreeRows.Rows12560

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12560
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12576

open EN.Certificate.ReplayDegreeRows.Rows12576

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12576
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12592

open EN.Certificate.ReplayDegreeRows.Rows12592

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12592
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12608

open EN.Certificate.ReplayDegreeRows.Rows12608

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12608
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12624

open EN.Certificate.ReplayDegreeRows.Rows12624

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12624
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12640

open EN.Certificate.ReplayDegreeRows.Rows12640

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12640
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12656

open EN.Certificate.ReplayDegreeRows.Rows12656

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12656
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12672

open EN.Certificate.ReplayDegreeRows.Rows12672

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12672
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12688

open EN.Certificate.ReplayDegreeRows.Rows12688

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12688
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12704

open EN.Certificate.ReplayDegreeRows.Rows12704

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12704
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12720

open EN.Certificate.ReplayDegreeRows.Rows12720

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12720
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12736

open EN.Certificate.ReplayDegreeRows.Rows12736

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12736
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12752

open EN.Certificate.ReplayDegreeRows.Rows12752

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12752
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12768

open EN.Certificate.ReplayDegreeRows.Rows12768

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12768
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12784

open EN.Certificate.ReplayDegreeRows.Rows12784

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12784
end
end

/- ENReplay.Batches.Support.B0050 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12800

open EN.Certificate.ReplayDegreeRows.Rows12800

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12800
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12816

open EN.Certificate.ReplayDegreeRows.Rows12816

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12816
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12832

open EN.Certificate.ReplayDegreeRows.Rows12832

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12832
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12848

open EN.Certificate.ReplayDegreeRows.Rows12848

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12848
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12864

open EN.Certificate.ReplayDegreeRows.Rows12864

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12864
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12880

open EN.Certificate.ReplayDegreeRows.Rows12880

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12880
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12896

open EN.Certificate.ReplayDegreeRows.Rows12896

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12896
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12912

open EN.Certificate.ReplayDegreeRows.Rows12912

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12912
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12928

open EN.Certificate.ReplayDegreeRows.Rows12928

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 1 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12928
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12944

open EN.Certificate.ReplayDegreeRows.Rows12944

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  rowCanonical12

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12944
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12960

open EN.Certificate.ReplayDegreeRows.Rows12960

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12960
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12976

open EN.Certificate.ReplayDegreeRows.Rows12976

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  rowCanonical7

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  rowCanonical10

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12976
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows12992

open EN.Certificate.ReplayDegreeRows.Rows12992

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  rowCanonical3

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  rowCanonical6

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows12992
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13008

open EN.Certificate.ReplayDegreeRows.Rows13008

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  rowCanonical2

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  rowCanonical5

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13008
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13024

open EN.Certificate.ReplayDegreeRows.Rows13024

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  rowCanonical13

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13024
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13040

open EN.Certificate.ReplayDegreeRows.Rows13040

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13040
end
end

/- ENReplay.Batches.Support.B0051 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13056

open EN.Certificate.ReplayDegreeRows.Rows13056

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  rowCanonical14

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13056
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13072

open EN.Certificate.ReplayDegreeRows.Rows13072

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  rowCanonical1

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  rowCanonical13

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13072
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13088

open EN.Certificate.ReplayDegreeRows.Rows13088

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  rowCanonical3

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  rowCanonical6

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  rowCanonical12

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13088
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13104

open EN.Certificate.ReplayDegreeRows.Rows13104

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  rowCanonical8

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13104
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13120

open EN.Certificate.ReplayDegreeRows.Rows13120

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13120
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13136

open EN.Certificate.ReplayDegreeRows.Rows13136

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  rowCanonical6

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13136
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13152

open EN.Certificate.ReplayDegreeRows.Rows13152

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13152
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13168

open EN.Certificate.ReplayDegreeRows.Rows13168

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13168
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13184

open EN.Certificate.ReplayDegreeRows.Rows13184

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  rowCanonical0

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  rowCanonical12

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13184
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13200

open EN.Certificate.ReplayDegreeRows.Rows13200

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  rowCanonical14

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13200
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13216

open EN.Certificate.ReplayDegreeRows.Rows13216

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13216
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13232

open EN.Certificate.ReplayDegreeRows.Rows13232

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  rowCanonical6

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13232
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13248

open EN.Certificate.ReplayDegreeRows.Rows13248

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  rowCanonical8

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  rowCanonical14

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13248
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13264

open EN.Certificate.ReplayDegreeRows.Rows13264

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  rowCanonical4

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 5 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 5 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 2 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13264
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13280

open EN.Certificate.ReplayDegreeRows.Rows13280

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  rowCanonical0

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 5 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 5 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  rowCanonical12

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 5 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 0 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13280
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows13296

open EN.Certificate.ReplayDegreeRows.Rows13296

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 5 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  rowCanonical8

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 5 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 4 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK15)

theorem canonical : ReplayCanonicalSupport
    ((rows.map degreeReplayTerms).flatMap fun (q, l) => scaleReplayTerms q l) := by
  rw [List.flatMap_map]
  apply ReplayCanonicalSupport.flatMap
  intro row hrow
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (rowCanonical0).scale (degreeReplayTerms row0).1
  · exact (rowCanonical1).scale (degreeReplayTerms row1).1
  · exact (rowCanonical2).scale (degreeReplayTerms row2).1
  · exact (rowCanonical3).scale (degreeReplayTerms row3).1
  · exact (rowCanonical4).scale (degreeReplayTerms row4).1
  · exact (rowCanonical5).scale (degreeReplayTerms row5).1
  · exact (rowCanonical6).scale (degreeReplayTerms row6).1
  · exact (rowCanonical7).scale (degreeReplayTerms row7).1
  · exact (rowCanonical8).scale (degreeReplayTerms row8).1
  · exact (rowCanonical9).scale (degreeReplayTerms row9).1
  · exact (rowCanonical10).scale (degreeReplayTerms row10).1
  · exact (rowCanonical11).scale (degreeReplayTerms row11).1
  · exact (rowCanonical12).scale (degreeReplayTerms row12).1
  · exact (rowCanonical13).scale (degreeReplayTerms row13).1
  · exact (rowCanonical14).scale (degreeReplayTerms row14).1
  · exact (rowCanonical15).scale (degreeReplayTerms row15).1

end EN.Certificate.ReplayCertifiedSupport.DegreeRows13296
end
end
