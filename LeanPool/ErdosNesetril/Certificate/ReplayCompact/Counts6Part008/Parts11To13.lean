/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 1749, in enumeration order. -/
def actions88 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
]

theorem actionsOK88 : compactStabilizer (1749 : ActiveMask 4) = actions88 := by
  decide +kernel

theorem maskCount88 : (compactKeysOfMask (1749 : ActiveMask 4)
    (compactStabilizer (1749 : ActiveMask 4))).length = 110 := by
  rw [actionsOK88, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1751, in enumeration order. -/
def actions89 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
]

theorem actionsOK89 : compactStabilizer (1751 : ActiveMask 4) = actions89 := by
  decide +kernel

theorem maskCount89 : (compactKeysOfMask (1751 : ActiveMask 4)
    (compactStabilizer (1751 : ActiveMask 4))).length = 141 := by
  rw [actionsOK89, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1759, in enumeration order. -/
def actions90 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩,
  ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩,
  ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩,
  ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
]

theorem actionsOK90 : compactStabilizer (1759 : ActiveMask 4) = actions90 := by
  decide +kernel

theorem maskCount90 : (compactKeysOfMask (1759 : ActiveMask 4)
    (compactStabilizer (1759 : ActiveMask 4))).length = 60 := by
  rw [actionsOK90, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount91 : (compactKeysOfMask (1775 : ActiveMask 4)
    (compactStabilizer (1775 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 1780, in enumeration order. -/
def actions92 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
]

theorem actionsOK92 : compactStabilizer (1780 : ActiveMask 4) = actions92 := by
  decide +kernel

theorem maskCount92 : (compactKeysOfMask (1780 : ActiveMask 4)
    (compactStabilizer (1780 : ActiveMask 4))).length = 118 := by
  rw [actionsOK92, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1781, in enumeration order. -/
def actions93 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK93 : compactStabilizer (1781 : ActiveMask 4) = actions93 := by
  decide +kernel

theorem maskCount93 : (compactKeysOfMask (1781 : ActiveMask 4)
    (compactStabilizer (1781 : ActiveMask 4))).length = 252 := by
  rw [actionsOK93, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1783, in enumeration order. -/
def actions94 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
]

theorem actionsOK94 : compactStabilizer (1783 : ActiveMask 4) = actions94 := by
  decide +kernel

theorem maskCount94 : (compactKeysOfMask (1783 : ActiveMask 4)
    (compactStabilizer (1783 : ActiveMask 4))).length = 180 := by
  rw [actionsOK94, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1788, in enumeration order. -/
def actions95 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK95 : compactStabilizer (1788 : ActiveMask 4) = actions95 := by
  decide +kernel

theorem maskCount95 : (compactKeysOfMask (1788 : ActiveMask 4)
    (compactStabilizer (1788 : ActiveMask 4))).length = 90 := by
  rw [actionsOK95, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 11 of the active mask enumeration, in canonical order. -/
def maskPart11 : List (ActiveMask 4) := [1749, 1751, 1759, 1775, 1780, 1781, 1783, 1788]
/-- Part 11 of the canonical pattern counts, in the corresponding mask order. -/
def countPart11 : List Nat := [110, 141, 60, 0, 118, 252, 180, 90]

theorem partCheck11 : maskPart11.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart11 := by
  simp only [maskPart11, countPart11, List.map_cons, List.map_nil, maskCount88,
    maskCount89, maskCount90, maskCount91, maskCount92, maskCount93,
    maskCount94, maskCount95]

end EN.Certificate.ReplayCompact.Counts6

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 1789, in enumeration order. -/
def actions96 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
]

theorem actionsOK96 : compactStabilizer (1789 : ActiveMask 4) = actions96 := by
  decide +kernel

theorem maskCount96 : (compactKeysOfMask (1789 : ActiveMask 4)
    (compactStabilizer (1789 : ActiveMask 4))).length = 180 := by
  rw [actionsOK96, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1791, in enumeration order. -/
def actions97 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK97 : compactStabilizer (1791 : ActiveMask 4) = actions97 := by
  decide +kernel

theorem maskCount97 : (compactKeysOfMask (1791 : ActiveMask 4)
    (compactStabilizer (1791 : ActiveMask 4))).length = 134 := by
  rw [actionsOK97, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1880, in enumeration order. -/
def actions98 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩,
  ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩,
  ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩,
  ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩,
  ⟨#[3, 5, 4, 0, 2, 1], #[3, 5, 4, 0, 2, 1]⟩,
  ⟨#[4, 3, 5, 1, 0, 2], #[4, 3, 5, 1, 0, 2]⟩,
  ⟨#[4, 5, 3, 1, 2, 0], #[5, 3, 4, 2, 0, 1]⟩,
  ⟨#[5, 3, 4, 2, 0, 1], #[4, 5, 3, 1, 2, 0]⟩,
  ⟨#[5, 4, 3, 2, 1, 0], #[5, 4, 3, 2, 1, 0]⟩
]

theorem actionsOK98 : compactStabilizer (1880 : ActiveMask 4) = actions98 := by
  decide +kernel

theorem maskCount98 : (compactKeysOfMask (1880 : ActiveMask 4)
    (compactStabilizer (1880 : ActiveMask 4))).length = 16 := by
  rw [actionsOK98, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1881, in enumeration order. -/
def actions99 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
]

theorem actionsOK99 : compactStabilizer (1881 : ActiveMask 4) = actions99 := by
  decide +kernel

theorem maskCount99 : (compactKeysOfMask (1881 : ActiveMask 4)
    (compactStabilizer (1881 : ActiveMask 4))).length = 104 := by
  rw [actionsOK99, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1883, in enumeration order. -/
def actions100 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
]

theorem actionsOK100 : compactStabilizer (1883 : ActiveMask 4) = actions100 := by
  decide +kernel

theorem maskCount100 : (compactKeysOfMask (1883 : ActiveMask 4)
    (compactStabilizer (1883 : ActiveMask 4))).length = 132 := by
  rw [actionsOK100, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1884, in enumeration order. -/
def actions101 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩,
  ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩,
  ⟨#[3, 5, 4, 0, 2, 1], #[3, 5, 4, 0, 2, 1]⟩
]

theorem actionsOK101 : compactStabilizer (1884 : ActiveMask 4) = actions101 := by
  decide +kernel

theorem maskCount101 : (compactKeysOfMask (1884 : ActiveMask 4)
    (compactStabilizer (1884 : ActiveMask 4))).length = 55 := by
  rw [actionsOK101, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1885, in enumeration order. -/
def actions102 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK102 : compactStabilizer (1885 : ActiveMask 4) = actions102 := by
  decide +kernel

theorem maskCount102 : (compactKeysOfMask (1885 : ActiveMask 4)
    (compactStabilizer (1885 : ActiveMask 4))).length = 252 := by
  rw [actionsOK102, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1887, in enumeration order. -/
def actions103 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
]

theorem actionsOK103 : compactStabilizer (1887 : ActiveMask 4) = actions103 := by
  decide +kernel

theorem maskCount103 : (compactKeysOfMask (1887 : ActiveMask 4)
    (compactStabilizer (1887 : ActiveMask 4))).length = 165 := by
  rw [actionsOK103, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 12 of the active mask enumeration, in canonical order. -/
def maskPart12 : List (ActiveMask 4) := [1789, 1791, 1880, 1881, 1883, 1884, 1885, 1887]
/-- Part 12 of the canonical pattern counts, in the corresponding mask order. -/
def countPart12 : List Nat := [180, 134, 16, 104, 132, 55, 252, 165]

theorem partCheck12 : maskPart12.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart12 := by
  simp only [maskPart12, countPart12, List.map_cons, List.map_nil, maskCount96,
    maskCount97, maskCount98, maskCount99, maskCount100, maskCount101,
    maskCount102, maskCount103]

end EN.Certificate.ReplayCompact.Counts6

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 1915, in enumeration order. -/
def actions104 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩,
  ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
]

theorem actionsOK104 : compactStabilizer (1915 : ActiveMask 4) = actions104 := by
  decide +kernel

theorem maskCount104 : (compactKeysOfMask (1915 : ActiveMask 4)
    (compactStabilizer (1915 : ActiveMask 4))).length = 60 := by
  rw [actionsOK104, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1916, in enumeration order. -/
def actions105 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
]

theorem actionsOK105 : compactStabilizer (1916 : ActiveMask 4) = actions105 := by
  decide +kernel

theorem maskCount105 : (compactKeysOfMask (1916 : ActiveMask 4)
    (compactStabilizer (1916 : ActiveMask 4))).length = 135 := by
  rw [actionsOK105, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1917, in enumeration order. -/
def actions106 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK106 : compactStabilizer (1917 : ActiveMask 4) = actions106 := by
  decide +kernel

theorem maskCount106 : (compactKeysOfMask (1917 : ActiveMask 4)
    (compactStabilizer (1917 : ActiveMask 4))).length = 315 := by
  rw [actionsOK106, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1919, in enumeration order. -/
def actions107 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
]

theorem actionsOK107 : compactStabilizer (1919 : ActiveMask 4) = actions107 := by
  decide +kernel

theorem maskCount107 : (compactKeysOfMask (1919 : ActiveMask 4)
    (compactStabilizer (1919 : ActiveMask 4))).length = 203 := by
  rw [actionsOK107, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 2012, in enumeration order. -/
def actions108 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 1, 0, 2], #[4, 3, 5, 0, 1, 2]⟩,
  ⟨#[4, 3, 5, 1, 0, 2], #[4, 3, 5, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
]

theorem actionsOK108 : compactStabilizer (2012 : ActiveMask 4) = actions108 := by
  decide +kernel

theorem maskCount108 : (compactKeysOfMask (2012 : ActiveMask 4)
    (compactStabilizer (2012 : ActiveMask 4))).length = 42 := by
  rw [actionsOK108, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 2013, in enumeration order. -/
def actions109 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
]

theorem actionsOK109 : compactStabilizer (2013 : ActiveMask 4) = actions109 := by
  decide +kernel

theorem maskCount109 : (compactKeysOfMask (2013 : ActiveMask 4)
    (compactStabilizer (2013 : ActiveMask 4))).length = 105 := by
  rw [actionsOK109, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 2014, in enumeration order. -/
def actions110 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
]

theorem actionsOK110 : compactStabilizer (2014 : ActiveMask 4) = actions110 := by
  decide +kernel

theorem maskCount110 : (compactKeysOfMask (2014 : ActiveMask 4)
    (compactStabilizer (2014 : ActiveMask 4))).length = 180 := by
  rw [actionsOK110, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 2015, in enumeration order. -/
def actions111 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
]

theorem actionsOK111 : compactStabilizer (2015 : ActiveMask 4) = actions111 := by
  decide +kernel

theorem maskCount111 : (compactKeysOfMask (2015 : ActiveMask 4)
    (compactStabilizer (2015 : ActiveMask 4))).length = 225 := by
  rw [actionsOK111, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 13 of the active mask enumeration, in canonical order. -/
def maskPart13 : List (ActiveMask 4) := [1915, 1916, 1917, 1919, 2012, 2013, 2014, 2015]
/-- Part 13 of the canonical pattern counts, in the corresponding mask order. -/
def countPart13 : List Nat := [60, 135, 315, 203, 42, 105, 180, 225]

theorem partCheck13 : maskPart13.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart13 := by
  simp only [maskPart13, countPart13, List.map_cons, List.map_nil, maskCount104,
    maskCount105, maskCount106, maskCount107, maskCount108, maskCount109,
    maskCount110, maskCount111]

end EN.Certificate.ReplayCompact.Counts6
