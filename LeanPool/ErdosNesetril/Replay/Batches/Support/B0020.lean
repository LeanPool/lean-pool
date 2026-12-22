/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0080
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0084
public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0088

public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0092

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.Support.B0020 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05120

open EN.Certificate.ReplayDegreeRows.Rows05120

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05120
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05136

open EN.Certificate.ReplayDegreeRows.Rows05136

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05136
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05152

open EN.Certificate.ReplayDegreeRows.Rows05152

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05152
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05168

open EN.Certificate.ReplayDegreeRows.Rows05168

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05168
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05184

open EN.Certificate.ReplayDegreeRows.Rows05184

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05184
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05200

open EN.Certificate.ReplayDegreeRows.Rows05200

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
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05200
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05216

open EN.Certificate.ReplayDegreeRows.Rows05216

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05216
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05232

open EN.Certificate.ReplayDegreeRows.Rows05232

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05232
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05248

open EN.Certificate.ReplayDegreeRows.Rows05248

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
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05248
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05264

open EN.Certificate.ReplayDegreeRows.Rows05264

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05264
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05280

open EN.Certificate.ReplayDegreeRows.Rows05280

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05280
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05296

open EN.Certificate.ReplayDegreeRows.Rows05296

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05296
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05312

open EN.Certificate.ReplayDegreeRows.Rows05312

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05312
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05328

open EN.Certificate.ReplayDegreeRows.Rows05328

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
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05328
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05344

open EN.Certificate.ReplayDegreeRows.Rows05344

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 3 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05344
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05360

open EN.Certificate.ReplayDegreeRows.Rows05360

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05360
end
end

/- ENReplay.Batches.Support.B0021 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05376

open EN.Certificate.ReplayDegreeRows.Rows05376

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05376
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05392

open EN.Certificate.ReplayDegreeRows.Rows05392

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
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05392
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05408

open EN.Certificate.ReplayDegreeRows.Rows05408

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05408
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05424

open EN.Certificate.ReplayDegreeRows.Rows05424

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05424
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05440

open EN.Certificate.ReplayDegreeRows.Rows05440

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05440
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05456

open EN.Certificate.ReplayDegreeRows.Rows05456

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05456
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05472

open EN.Certificate.ReplayDegreeRows.Rows05472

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
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05472
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05488

open EN.Certificate.ReplayDegreeRows.Rows05488

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 0 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05488
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05504

open EN.Certificate.ReplayDegreeRows.Rows05504

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05504
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05520

open EN.Certificate.ReplayDegreeRows.Rows05520

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 2 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05520
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05536

open EN.Certificate.ReplayDegreeRows.Rows05536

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
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05536
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05552

open EN.Certificate.ReplayDegreeRows.Rows05552

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05552
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05568

open EN.Certificate.ReplayDegreeRows.Rows05568

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 1 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05568
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05584

open EN.Certificate.ReplayDegreeRows.Rows05584

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05584
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05600

open EN.Certificate.ReplayDegreeRows.Rows05600

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 3 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05600
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05616

open EN.Certificate.ReplayDegreeRows.Rows05616

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern13 sizeOK13 2 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05616
end
end

/- ENReplay.Batches.Support.B0022 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05632

open EN.Certificate.ReplayDegreeRows.Rows05632

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05632
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05648

open EN.Certificate.ReplayDegreeRows.Rows05648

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
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05648
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05664

open EN.Certificate.ReplayDegreeRows.Rows05664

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
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 1 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05664
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05680

open EN.Certificate.ReplayDegreeRows.Rows05680

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05680
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05696

open EN.Certificate.ReplayDegreeRows.Rows05696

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
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05696
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05712

open EN.Certificate.ReplayDegreeRows.Rows05712

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 0 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern9 sizeOK9 4 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05712
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05728

open EN.Certificate.ReplayDegreeRows.Rows05728

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05728
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05744

open EN.Certificate.ReplayDegreeRows.Rows05744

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
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05744
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05760

open EN.Certificate.ReplayDegreeRows.Rows05760

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 2 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05760
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05776

open EN.Certificate.ReplayDegreeRows.Rows05776

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 0 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 1 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05776
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05792

open EN.Certificate.ReplayDegreeRows.Rows05792

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05792
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05808

open EN.Certificate.ReplayDegreeRows.Rows05808

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 3 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05808
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05824

open EN.Certificate.ReplayDegreeRows.Rows05824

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
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 4 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05824
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05840

open EN.Certificate.ReplayDegreeRows.Rows05840

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 1 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 0 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 3 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 2 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05840
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05856

open EN.Certificate.ReplayDegreeRows.Rows05856

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 0 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 2 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 4 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 4 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 5 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05856
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05872

open EN.Certificate.ReplayDegreeRows.Rows05872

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
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05872
end
end

/- ENReplay.Batches.Support.B0023 -/
section
section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05888

open EN.Certificate.ReplayDegreeRows.Rows05888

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
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 4 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 5 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 1 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 0 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 3 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 2 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05888
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05904

open EN.Certificate.ReplayDegreeRows.Rows05904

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
  replayDegreeOK_canonical pattern6 sizeOK6 0 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 2 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05904
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05920

open EN.Certificate.ReplayDegreeRows.Rows05920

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
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05920
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05936

open EN.Certificate.ReplayDegreeRows.Rows05936

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05936
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05952

open EN.Certificate.ReplayDegreeRows.Rows05952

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
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 4 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05952
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05968

open EN.Certificate.ReplayDegreeRows.Rows05968

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05968
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows05984

open EN.Certificate.ReplayDegreeRows.Rows05984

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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows05984
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06000

open EN.Certificate.ReplayDegreeRows.Rows06000

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 5 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 1 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 4 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 4 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 5 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 1 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 0 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 3 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06000
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06016

open EN.Certificate.ReplayDegreeRows.Rows06016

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
  replayDegreeOK_canonical pattern7 sizeOK7 1 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK7)

theorem rowCanonical8 : ReplayCanonicalSupport (degreeReplayTerms row8).2 :=
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 3 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 4 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 0 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 2 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06016
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06032

open EN.Certificate.ReplayDegreeRows.Rows06032

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 4 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 5 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 1 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 0 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 3 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 2 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern13 sizeOK13 1 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06032
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06048

open EN.Certificate.ReplayDegreeRows.Rows06048

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 4 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 0 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 1 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 2 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 3 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 4 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 5 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern11 sizeOK11 2 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06048
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06064

open EN.Certificate.ReplayDegreeRows.Rows06064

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
  replayDegreeOK_canonical pattern8 sizeOK8 0 row8 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK8)

theorem rowCanonical9 : ReplayCanonicalSupport (degreeReplayTerms row9).2 :=
  replayDegreeOK_canonical pattern9 sizeOK9 1 row9 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK9)

theorem rowCanonical10 : ReplayCanonicalSupport (degreeReplayTerms row10).2 :=
  replayDegreeOK_canonical pattern10 sizeOK10 2 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 3 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 4 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 5 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06064
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06080

open EN.Certificate.ReplayDegreeRows.Rows06080

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 1 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 3 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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
  replayDegreeOK_canonical pattern14 sizeOK14 0 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06080
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06096

open EN.Certificate.ReplayDegreeRows.Rows06096

theorem rowCanonical0 : ReplayCanonicalSupport (degreeReplayTerms row0).2 :=
  replayDegreeOK_canonical pattern0 sizeOK0 2 row0 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK0)

theorem rowCanonical1 : ReplayCanonicalSupport (degreeReplayTerms row1).2 :=
  replayDegreeOK_canonical pattern1 sizeOK1 3 row1 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK1)

theorem rowCanonical2 : ReplayCanonicalSupport (degreeReplayTerms row2).2 :=
  replayDegreeOK_canonical pattern2 sizeOK2 4 row2 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK2)

theorem rowCanonical3 : ReplayCanonicalSupport (degreeReplayTerms row3).2 :=
  replayDegreeOK_canonical pattern3 sizeOK3 5 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK3)

theorem rowCanonical4 : ReplayCanonicalSupport (degreeReplayTerms row4).2 :=
  replayDegreeOK_canonical pattern4 sizeOK4 0 row4 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK4)

theorem rowCanonical5 : ReplayCanonicalSupport (degreeReplayTerms row5).2 :=
  replayDegreeOK_canonical pattern5 sizeOK5 1 row5 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK5)

theorem rowCanonical6 : ReplayCanonicalSupport (degreeReplayTerms row6).2 :=
  replayDegreeOK_canonical pattern6 sizeOK6 2 row6 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK6)

theorem rowCanonical7 : ReplayCanonicalSupport (degreeReplayTerms row7).2 :=
  replayDegreeOK_canonical pattern7 sizeOK7 3 row7 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06096
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06112

open EN.Certificate.ReplayDegreeRows.Rows06112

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
  replayDegreeOK_canonical pattern10 sizeOK10 0 row10 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK10)

theorem rowCanonical11 : ReplayCanonicalSupport (degreeReplayTerms row11).2 :=
  replayDegreeOK_canonical pattern11 sizeOK11 1 row11 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK11)

theorem rowCanonical12 : ReplayCanonicalSupport (degreeReplayTerms row12).2 :=
  replayDegreeOK_canonical pattern12 sizeOK12 2 row12 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK12)

theorem rowCanonical13 : ReplayCanonicalSupport (degreeReplayTerms row13).2 :=
  replayDegreeOK_canonical pattern13 sizeOK13 3 row13 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK13)

theorem rowCanonical14 : ReplayCanonicalSupport (degreeReplayTerms row14).2 :=
  replayDegreeOK_canonical pattern14 sizeOK14 4 row14 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
    witnessOK14)

theorem rowCanonical15 : ReplayCanonicalSupport (degreeReplayTerms row15).2 :=
  replayDegreeOK_canonical pattern15 sizeOK15 5 row15 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06112
end

section
namespace EN.Certificate.ReplayCertifiedSupport.DegreeRows06128

open EN.Certificate.ReplayDegreeRows.Rows06128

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
  replayDegreeOK_canonical pattern3 sizeOK3 3 row3 (replayDegreeOK_of_cachedMasks _ _ _ _ _ _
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

end EN.Certificate.ReplayCertifiedSupport.DegreeRows06128
end
end
