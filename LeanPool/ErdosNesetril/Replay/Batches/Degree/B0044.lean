/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

meta import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Literal
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.VerifiedPattern
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.ReusableChecks
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Extensions
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P006
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P037

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0044 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2915421) 67108864, degreeTerms% "01300 1;01303 \
    -1;04220 -1;04328 -1;06219 -2;06673 -2;09097 -1;09227 -1;07605 -1;07792 -1;10285 -2;10485 -2;1\
    1206 -1;11431 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01303 P002.0708;04220 P002.0727;04328 P002.0712;06219 P002.0728;06673 P002.0714;06219 P002.072\
    9;06673 P002.0716;09097 P005.1853;09227 P002.0718;07605 P002.0731;07792 P002.0720;10285 P002.0\
    744;10485 P002.0722;10285 P002.0733;10485 P002.0724;11206 P002.0734;11431 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (70899) 2097152, degreeTerms% "01300 1;01302 -1;0\
    4998 -1;05501 -1;06219 -1;06673 -1;07421 -1;08346 -1;09097 -1;09227 -1;09751 -1;09866 -1;1028\
    5 -1;10485 -1;10936 -1;11005 -1;11206 -1;11431 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01302 P002.0745;04998 P002.0735;05501 P002.0713;06219 P002.0728;06673 P002.0714;07421 P005.185\
    4;08346 P002.0717;09097 P005.1853;09227 P002.0718;09751 P002.0746;09866 P002.0721;10285 P002.0\
    744;10485 P002.0722;10936 P002.0747;11005 P002.0725;11206 P002.0734;11431 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (70899) 2097152, degreeTerms% "01300 1;01302 -1;0\
    4998 -1;05501 -1;06219 -1;06673 -1;07421 -1;08346 -1;09097 -1;09227 -1;09751 -1;09866 -1;1028\
    5 -1;10485 -1;10936 -1;11005 -1;11206 -1;11431 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2632903) 67108864, degreeTerms% "01300 1;01301 \
    -1;07048 -1;07255 -1;07605 -1;07792 -1;09751 -2;09866 -2;10285 -2;10485 -2;10936 -1;11005 -1;1\
    1206 -1;11431 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01301 P002.0708;07048 P002.0741;07255 P002.0719;07605 P002.0731;07792 P002.0720;09751 P002.074\
    6;09866 P002.0721;10285 P002.0744;10485 P002.0722;09751 P002.0740;09866 P002.0723;10285 P002.0\
    733;10485 P002.0724;10936 P002.0747;11005 P002.0725;11206 P002.0734;11431 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4530979) 67108864, degreeTerms% "04216 1;04221 \
    -1;16033 -1;16090 -1;16935 -2;17238 -2;18866 -1;19343 -1;17118 -1;17329 -1;19108 -2;19616 -2;2\
    0831 -1;20962 -1;17293 -1;17349 -1;19537 -2;19647 -2;20946 -1;20992 -1;20149 -1;20429 -1;2110\
    7 -2;21156 -2;21217 -1;21251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04221 P005.1855;16033 P005.1856;16090 P005.1857;16935 P005.1858;17238 P005.1859;16935 P005.186\
    0;17238 P005.1861;18866 P005.1862;19343 P005.1863;17118 P005.1864;17329 P005.1865;19108 P005.1\
    866;19616 P005.1867;19108 P005.1868;19616 P005.1869;20831 P005.1870;20962 P005.1871;17293 P005\
    .1872;17349 P005.1873;19537 P005.1874;19647 P005.1875;19537 P005.1876;19647 P005.1877;20946 P0\
    05.1878;20992 P005.1879;20149 P005.1880;20429 P005.1881;21107 P005.1882;21156 P005.1883;21107 \
    P005.1884;21156 P005.1885;21217 P005.1886;21251 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5639587) 67108864, degreeTerms% "04216 1;04220 \
    -1;16043 -1;16090 -1;16960 -2;17238 -2;18878 -1;19343 -1;17278 -1;17329 -1;19506 -2;19616 -2;2\
    0932 -1;20962 -1;17132 -1;17349 -1;19130 -2;19647 -2;20854 -1;20992 -1;20160 -1;20429 -1;2112\
    8 -2;21156 -2;21226 -1;21251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04220 P005.1855;16043 P005.1888;16090 P005.1857;16960 P005.1889;17238 P005.1859;16960 P005.189\
    0;17238 P005.1861;18878 P005.1891;19343 P005.1863;17278 P005.1892;17329 P005.1865;19506 P005.1\
    893;19616 P005.1867;19506 P005.1894;19616 P005.1869;20932 P005.1895;20962 P005.1871;17132 P005\
    .1896;17349 P005.1873;19130 P005.1897;19647 P005.1875;19130 P005.1898;19647 P005.1877;20854 P0\
    05.1899;20992 P005.1879;20160 P005.1900;20429 P005.1881;21128 P005.1919;21156 P005.1883;21128 \
    P005.1902;21156 P005.1885;21226 P005.1903;21251 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4293097) 67108864, degreeTerms% "04216 1;04\
    219 -1;16860 -1;16935 -1;16960 -1;17238 -1;18830 -1;18866 -1;18878 -1;19343 -1;19018 -1;19\
    108 -1;19506 -1;19616 -1;20807 -1;20831 -1;20932 -1;20962 -1;19040 -1;19537 -1;19130 -1;19\
    647 -1;20816 -1;20946 -1;20854 -1;20992 -1;21091 -1;21107 -1;21128 -1;21156 -1;21180 -1;21\
    217 -1;21226 -1;21251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04219 P006.1920;16860 P005.1904;16935 P005.1858;16960 P005.1889;17238 P005.1859;18830 P005.190\
    5;18866 P005.1862;18878 P005.1891;19343 P005.1863;19018 P005.1906;19108 P005.1866;19506 P005.1\
    893;19616 P005.1867;20807 P005.1907;20831 P005.1870;20932 P005.1895;20962 P005.1871;19040 P005\
    .1908;19537 P005.1874;19130 P005.1897;19647 P005.1875;20816 P005.1909;20946 P005.1878;20854 P0\
    05.1899;20992 P005.1879;21091 P006.1921;21107 P005.1882;21128 P005.1919;21156 P005.1883;21180 \
    P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4293097) 67108864, degreeTerms% "04216 1;04\
    219 -1;16860 -1;16935 -1;16960 -1;17238 -1;18830 -1;18866 -1;18878 -1;19343 -1;19018 -1;19\
    108 -1;19506 -1;19616 -1;20807 -1;20831 -1;20932 -1;20962 -1;19040 -1;19537 -1;19130 -1;19\
    647 -1;20816 -1;20946 -1;20854 -1;20992 -1;21091 -1;21107 -1;21128 -1;21156 -1;21180 -1;21\
    217 -1;21226 -1;21251 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (580587) 16777216, degreeTerms% "04216 1;0421\
    8 -1;17015 -1;17118 -1;17278 -1;17329 -1;19018 -2;19108 -2;19506 -2;19616 -2;20807 -1;2083\
    1 -1;20932 -1;20962 -1;20110 -1;20149 -1;20160 -1;20429 -1;21091 -2;21107 -2;21128 -2;2115\
    6 -2;21180 -1;21217 -1;21226 -1;21251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04218 P005.1855;17015 P005.1916;17118 P005.1864;17278 P005.1892;17329 P005.1865;19018 P005.190\
    6;19108 P005.1866;19506 P005.1893;19616 P005.1867;19018 P005.1913;19108 P005.1868;19506 P005.1\
    894;19616 P005.1869;20807 P005.1907;20831 P005.1870;20932 P005.1895;20962 P005.1871;20110 P005\
    .1917;20149 P005.1880;20160 P005.1900;20429 P005.1881;21091 P006.1921;21107 P005.1882;21128 P0\
    05.1919;21156 P005.1883;21091 P005.1915;21107 P005.1884;21128 P005.1902;21156 P005.1885;21180 \
    P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (933591) 16777216, degreeTerms% "04216 1;0421\
    7 -1;17029 -1;17293 -1;17132 -1;17349 -1;19040 -2;19537 -2;19130 -2;19647 -2;20816 -1;2094\
    6 -1;20854 -1;20992 -1;20110 -1;20149 -1;20160 -1;20429 -1;21091 -2;21107 -2;21128 -2;2115\
    6 -2;21180 -1;21217 -1;21226 -1;21251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04217 P005.1855;17029 P005.1918;17293 P005.1872;17132 P005.1896;17349 P005.1873;19040 P005.190\
    8;19537 P005.1874;19130 P005.1897;19647 P005.1875;19040 P005.1914;19537 P005.1876;19130 P005.1\
    898;19647 P005.1877;20816 P005.1909;20946 P005.1878;20854 P005.1899;20992 P005.1879;20110 P005\
    .1917;20149 P005.1880;20160 P005.1900;20429 P005.1881;21091 P006.1921;21107 P005.1882;21128 P0\
    05.1919;21156 P005.1883;21091 P005.1915;21107 P005.1884;21128 P005.1902;21156 P005.1885;21180 \
    P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At5
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (6386729) 67108864, degreeTerms% "01319 1;01328 \
    -1;04084 -1;04334 -1;05515 -1;06680 -1;05557 -1;06720 -1;08359 -1;09234 -1;07231 -1;07760 -1;0\
    9873 -1;10492 -1;09915 -1;10541 -1;11012 -1;11438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01328 P002.0708;04084 P002.0711;04334 P002.0712;05515 P002.0713;06680 P002.0714;05557 P002.071\
    5;06720 P002.0716;08359 P002.0717;09234 P002.0718;07231 P002.0719;07760 P002.0720;09873 P002.0\
    721;10492 P002.0722;09915 P002.0723;10541 P002.0724;11012 P002.0725;11438 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7869287) 67108864, degreeTerms% "01319 1;0\
    1323 -1;04227 -1;04334 -1;06226 -1;06680 -1;06268 -1;06720 -1;09103 -1;09234 -1;07575 -1;0\
    7760 -1;10286 -1;10492 -1;10317 -1;10541 -1;11213 -1;11438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01323 P002.0708;04227 P002.0727;04334 P002.0712;06226 P002.0728;06680 P002.0714;06268 P002.072\
    9;06720 P002.0716;09103 P005.1853;09234 P002.0718;07575 P002.0731;07760 P002.0720;10286 P002.0\
    732;10492 P002.0722;10317 P002.0733;10541 P002.0724;11213 P002.0734;11438 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (989235) 67108864, degreeTerms% "01319 1;01322 -\
    1;05005 -1;05515 -1;06226 -1;06680 -1;07433 -1;08359 -1;09103 -1;09234 -1;09752 -1;09873 -1;10\
    286 -1;10492 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01322 P002.0708;05005 P002.0735;05515 P002.0713;06226 P002.0728;06680 P002.0714;07433 P005.185\
    4;08359 P002.0717;09103 P005.1853;09234 P002.0718;09752 P002.0749;09873 P002.0721;10286 P002.0\
    732;10492 P002.0722;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (827227) 33554432, degreeTerms% "01319 1;01321 -\
    1;05023 -1;05557 -1;06268 -1;06720 -1;07433 -1;08359 -1;09103 -1;09234 -1;09768 -1;09915 -1;10\
    317 -1;10541 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01321 P002.0708;05023 P002.0739;05557 P002.0715;06268 P002.0729;06720 P002.0716;07433 P005.185\
    4;08359 P002.0717;09103 P005.1853;09234 P002.0718;09768 P002.0740;09915 P002.0723;10317 P002.0\
    733;10541 P002.0724;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1653223) 16777216, degreeTerms% "01319 1;0\
    1320 -1;07022 -1;07231 -1;07575 -1;07760 -1;09752 -1;09873 -1;10286 -1;10492 -1;09768 -1;0\
    9915 -1;10317 -1;10541 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01320 P002.0708;07022 P002.0741;07231 P002.0719;07575 P002.0731;07760 P002.0720;09752 P002.074\
    9;09873 P002.0721;10286 P002.0732;10492 P002.0722;09768 P002.0740;09915 P002.0723;10317 P002.0\
    733;10541 P002.0724;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5688775) 33554432, degreeTerms% "04222 1;0\
    4228 -1;16034 -1;16091 -1;16936 -1;17239 -1;16949 -1;17246 -1;18867 -1;19344 -1;17119 -1;1\
    7330 -1;19109 -1;19617 -1;19116 -1;19625 -1;20832 -1;20963 -1;17290 -1;17346 -1;19536 -1;1\
    9646 -1;19541 -1;19651 -1;20947 -1;20993 -1;20143 -1;20423 -1;21108 -1;21157 -1;21116 -1;2\
    1162 -1;21218 -1;21252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04228 P005.1855;16034 P005.1856;16091 P005.1857;16936 P005.1858;17239 P005.1859;16949 P005.186\
    0;17246 P005.1861;18867 P005.1862;19344 P005.1863;17119 P005.1864;17330 P005.1865;19109 P005.1\
    866;19617 P005.1867;19116 P005.1868;19625 P005.1869;20832 P005.1870;20963 P005.1871;17290 P005\
    .1872;17346 P005.1873;19536 P005.1874;19646 P005.1875;19541 P005.1876;19651 P005.1877;20947 P0\
    05.1878;20993 P005.1879;20143 P005.1880;20423 P005.1881;21108 P005.1882;21157 P005.1883;21116 \
    P005.1884;21162 P005.1885;21218 P005.1886;21252 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (612245) 67108864, degreeTerms% "04222 1;0422\
    7 -1;16044 -1;16091 -1;16961 -1;17239 -1;16964 -1;17246 -1;18879 -1;19344 -1;17279 -1;1733\
    0 -1;19507 -1;19617 -1;19515 -1;19625 -1;20933 -1;20963 -1;17129 -1;17346 -1;19129 -1;1964\
    6 -1;19134 -1;19651 -1;20855 -1;20993 -1;20156 -1;20423 -1;21128 -1;21157 -1;21130 -1;2116\
    2 -1;21227 -1;21252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04227 P005.1855;16044 P005.1888;16091 P005.1857;16961 P005.1889;17239 P005.1859;16964 P005.189\
    0;17246 P005.1861;18879 P005.1891;19344 P005.1863;17279 P005.1892;17330 P005.1865;19507 P005.1\
    893;19617 P005.1867;19515 P005.1894;19625 P005.1869;20933 P005.1895;20963 P005.1871;17129 P005\
    .1896;17346 P005.1873;19129 P005.1897;19646 P005.1875;19134 P005.1898;19651 P005.1877;20855 P0\
    05.1899;20993 P005.1879;20156 P005.1900;20423 P005.1881;21128 P005.1901;21157 P005.1883;21130 \
    P006.1922;21162 P005.1885;21227 P005.1903;21252 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At1
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-10182751) 67108864, degreeTerms% "04222 1;0\
    4226 -1;16861 -1;16936 -1;16961 -1;17239 -1;18831 -1;18867 -1;18879 -1;19344 -1;19019 -1;1\
    9109 -1;19507 -1;19617 -1;20808 -1;20832 -1;20933 -1;20963 -1;19039 -1;19536 -1;19129 -1;1\
    9646 -1;20817 -1;20947 -1;20855 -1;20993 -1;21091 -1;21108 -1;21128 -1;21157 -1;21181 -1;2\
    1218 -1;21227 -1;21252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04226 P005.1855;16861 P005.1904;16936 P005.1858;16961 P005.1889;17239 P005.1859;18831 P005.190\
    5;18867 P005.1862;18879 P005.1891;19344 P005.1863;19019 P005.1906;19109 P005.1866;19507 P005.1\
    893;19617 P005.1867;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;19039 P005\
    .1908;19536 P005.1874;19129 P005.1897;19646 P005.1875;20817 P005.1909;20947 P005.1878;20855 P0\
    05.1899;20993 P005.1879;21091 P005.1910;21108 P005.1882;21128 P005.1901;21157 P005.1883;21181 \
    P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1339727) 8388608, degreeTerms% "04222 1;04225 -\
    1;16867 -1;16949 -1;16964 -1;17246 -1;18831 -1;18867 -1;18879 -1;19344 -1;19026 -1;19116 -1;19\
    515 -1;19625 -1;20808 -1;20832 -1;20933 -1;20963 -1;19044 -1;19541 -1;19134 -1;19651 -1;20817 \
    -1;20947 -1;20855 -1;20993 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;2\
    1252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04225 P005.1855;16867 P005.1912;16949 P005.1860;16964 P005.1890;17246 P005.1861;18831 P005.190\
    5;18867 P005.1862;18879 P005.1891;19344 P005.1863;19026 P005.1913;19116 P005.1868;19515 P005.1\
    894;19625 P005.1869;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;19044 P005\
    .1914;19541 P005.1876;19134 P005.1898;19651 P005.1877;20817 P005.1909;20947 P005.1878;20855 P0\
    05.1899;20993 P005.1879;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 \
    P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At3
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6749623) 33554432, degreeTerms% "04222 1;04224 -\
    1;17016 -1;17119 -1;17279 -1;17330 -1;19019 -1;19109 -1;19507 -1;19617 -1;19026 -1;19116 -1;19\
    515 -1;19625 -1;20808 -1;20832 -1;20933 -1;20963 -1;20104 -1;20143 -1;20156 -1;20423 -1;21091 \
    -1;21108 -1;21128 -1;21157 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;2\
    1252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04224 P005.1855;17016 P005.1916;17119 P005.1864;17279 P005.1892;17330 P005.1865;19019 P005.190\
    6;19109 P005.1866;19507 P005.1893;19617 P005.1867;19026 P005.1913;19116 P005.1868;19515 P005.1\
    894;19625 P005.1869;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;20104 P005\
    .1917;20143 P005.1880;20156 P005.1900;20423 P005.1881;21091 P005.1910;21108 P005.1882;21128 P0\
    05.1901;21157 P005.1883;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 \
    P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1603425) 33554432, degreeTerms% "04222 1;04223 -\
    1;17026 -1;17290 -1;17129 -1;17346 -1;19039 -1;19536 -1;19129 -1;19646 -1;19044 -1;19541 -1;19\
    134 -1;19651 -1;20817 -1;20947 -1;20855 -1;20993 -1;20104 -1;20143 -1;20156 -1;20423 -1;21091 \
    -1;21108 -1;21128 -1;21157 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;2\
    1252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04223 P005.1855;17026 P005.1918;17290 P005.1872;17129 P005.1896;17346 P005.1873;19039 P005.190\
    8;19536 P005.1874;19129 P005.1897;19646 P005.1875;19044 P005.1914;19541 P005.1876;19134 P005.1\
    898;19651 P005.1877;20817 P005.1909;20947 P005.1878;20855 P005.1899;20993 P005.1879;20104 P005\
    .1917;20143 P005.1880;20156 P005.1900;20423 P005.1881;21091 P005.1910;21108 P005.1882;21128 P0\
    05.1901;21157 P005.1883;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 \
    P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At5
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1856877) 67108864, degreeTerms% "00493 1;00494 -\
    1;01349 -1;01737 -1;02577 -1;03162 -1;02714 -1;03245 -1;03133 -1;03619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00494 P002.0743;01349 P002.0696;02577 P002.0697;02714 P002.0698;03133 P002.0699;01737 P002.070\
    0;03162 P002.0701;03245 P002.0702;03619 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1856877) 67108864, degreeTerms% "00493 1;00494 -\
    1;01349 -1;01737 -1;02577 -1;03162 -1;02714 -1;03245 -1;03133 -1;03619 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-9227283) 67108864, degreeTerms% "00493 1;00505 \
    -1;01299 -1;02577 -2;03162 -1;01716 -1;03133 -2;03619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00505 P002.0695;01299 P002.0708;01716 P002.0709;02577 P002.0697;03133 P002.0699;02577 P002.070\
    5;03133 P002.0707;03162 P002.0701;03619 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-898747) 16777216, degreeTerms% "00493 1;00498 -\
    1;01436 -1;02714 -2;03245 -1;01716 -1;03133 -2;03619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00498 P002.0695;01436 P002.0710;01716 P002.0709;02714 P002.0698;03133 P002.0699;02714 P002.074\
    2;03133 P002.0707;03245 P002.0702;03619 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-8873721) 67108864, degreeTerms% "01340 1;01344 \
    -1;04233 -1;04340 -1;06233 -1;06687 -1;06289 -1;06733 -1;09116 -1;09262 -1;07611 -1;07806 -1;1\
    0298 -1;10520 -1;10351 -1;10576 -1;11220 -1;11445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01344 P002.0708;04233 P002.0727;04340 P002.0712;06233 P002.0728;06687 P002.0714;06289 P002.072\
    9;06733 P002.0716;09116 P002.0730;09262 P002.0718;07611 P002.0731;07806 P002.0720;10298 P002.0\
    732;10520 P002.0722;10351 P002.0733;10576 P002.0724;11220 P002.0734;11445 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1456851) 67108864, degreeTerms% "01340 1;0\
    1349 -1;04090 -1;04340 -1;05522 -1;06687 -1;05578 -1;06733 -1;08373 -1;09262 -1;07261 -1;0\
    7806 -1;09894 -1;10520 -1;09943 -1;10576 -1;11037 -1;11445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01349 P002.0708;04090 P002.0711;04340 P002.0712;05522 P002.0713;06687 P002.0714;05578 P002.071\
    5;06733 P002.0716;08373 P002.0717;09262 P002.0718;07261 P002.0719;07806 P002.0720;09894 P002.0\
    721;10520 P002.0722;09943 P002.0723;10576 P002.0724;11037 P002.0725;11445 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1814339) 33554432, degreeTerms% "01340 1;01343 \
    -1;04997 -1;06233 -1;05522 -1;06687 -1;07415 -1;09116 -1;08373 -1;09262 -1;09749 -1;10298 -1;0\
    9894 -1;10520 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01343 P002.0708;04997 P002.0751;05522 P002.0713;06233 P002.0728;06687 P002.0714;07415 P002.073\
    6;08373 P002.0717;09116 P002.0730;09262 P002.0718;09749 P002.0737;09894 P002.0721;10298 P002.0\
    732;10520 P002.0722;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3100527) 33554432, degreeTerms% "01340 1;0\
    1342 -1;05041 -1;06289 -1;05578 -1;06733 -1;07415 -1;09116 -1;08373 -1;09262 -1;09789 -1;1\
    0351 -1;09943 -1;10576 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01342 P002.0708;05041 P002.0739;05578 P002.0715;06289 P002.0729;06733 P002.0716;07415 P002.073\
    6;08373 P002.0717;09116 P002.0730;09262 P002.0718;09789 P002.0740;09943 P002.0723;10351 P002.0\
    733;10576 P002.0724;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-838851) 67108864, degreeTerms% "01340 1;01341 \
    -1;07055 -1;07611 -1;07261 -1;07806 -1;09749 -1;10298 -1;09894 -1;10520 -1;09789 -1;10351 -1;0\
    9943 -1;10576 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01341 P002.0708;07055 P002.0741;07261 P002.0719;07611 P002.0731;07806 P002.0720;09749 P002.073\
    7;09894 P002.0721;10298 P002.0732;10520 P002.0722;09789 P002.0740;09943 P002.0723;10351 P002.0\
    733;10576 P002.0724;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-962085) 33554432, degreeTerms% "04229 1;04233 \
    -1;16035 -1;16092 -1;16937 -1;17240 -1;16951 -1;17247 -1;18868 -1;19345 -1;17121 -1;17333 -2;1\
    9110 -1;19619 -2;19119 -1;19629 -2;20836 -1;20968 -2;17281 -1;19509 -1;19519 -1;20935 -1;2015\
    1 -1;20430 -1;21112 -1;21158 -1;21121 -1;21163 -1;21219 -1;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04233 P006.1924;16035 P005.1856;16092 P005.1857;16937 P005.1858;17240 P005.1859;16951 P005.186\
    0;17247 P005.1861;18868 P005.1862;19345 P005.1863;17121 P005.1864;17333 P005.1865;19110 P005.1\
    866;19619 P005.1867;19119 P005.1868;19629 P005.1869;20836 P005.1870;20968 P005.1871;17281 P005\
    .1872;17333 P005.1873;19509 P005.1874;19619 P005.1875;19519 P005.1876;19629 P005.1877;20935 P0\
    05.1878;20968 P005.1879;20151 P005.1880;20430 P005.1881;21112 P005.1882;21158 P005.1883;21121 \
    P005.1884;21163 P005.1885;21219 P005.1886;21253 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-962085) 33554432, degreeTerms% "04229 1;04233 \
    -1;16035 -1;16092 -1;16937 -1;17240 -1;16951 -1;17247 -1;18868 -1;19345 -1;17281 -1;17333 -2;1\
    9509 -1;19619 -2;19519 -1;19629 -2;20935 -1;20968 -2;17121 -1;19110 -1;19119 -1;20836 -1;2015\
    1 -1;20430 -1;21112 -1;21158 -1;21121 -1;21163 -1;21219 -1;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04233 P006.1924;16035 P005.1856;16092 P005.1857;16937 P005.1858;17240 P005.1859;16951 P005.186\
    0;17247 P005.1861;18868 P005.1862;19345 P005.1863;17121 P005.1864;17333 P005.1865;19110 P005.1\
    866;19619 P005.1867;19119 P005.1868;19629 P005.1869;20836 P005.1870;20968 P005.1871;17281 P005\
    .1872;17333 P005.1873;19509 P005.1874;19619 P005.1875;19519 P005.1876;19629 P005.1877;20935 P0\
    05.1878;20968 P005.1879;20151 P005.1880;20430 P005.1881;21112 P005.1882;21158 P005.1883;21121 \
    P005.1884;21163 P005.1885;21219 P005.1886;21253 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5011495) 33554432, degreeTerms% "04229 1;04232 \
    -1;16862 -1;16937 -2;17240 -1;18832 -1;18868 -2;19345 -1;19020 -2;19110 -2;19509 -2;19619 -2;2\
    0809 -2;20836 -2;20935 -2;20968 -2;21092 -1;21112 -2;21158 -1;21182 -1;21219 -2;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04232 P006.1924;16862 P005.1904;16937 P005.1858;16937 P005.1889;17240 P005.1859;18832 P005.190\
    5;18868 P005.1862;18868 P005.1891;19345 P005.1863;19020 P005.1906;19110 P005.1866;19509 P005.1\
    893;19619 P005.1867;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;19020 P005\
    .1908;19509 P005.1874;19110 P005.1897;19619 P005.1875;20809 P005.1909;20935 P005.1878;20836 P0\
    05.1899;20968 P005.1879;21092 P005.1910;21112 P005.1882;21112 P005.1901;21158 P005.1883;21182 \
    P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (2435217) 33554432, degreeTerms% "04229 1;04231 -\
    1;16868 -1;16951 -2;17247 -1;18832 -1;18868 -2;19345 -1;19029 -2;19119 -2;19519 -2;19629 -2;20\
    809 -2;20836 -2;20935 -2;20968 -2;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04231 P006.1924;16868 P005.1912;16951 P005.1860;16951 P005.1890;17247 P005.1861;18832 P005.190\
    5;18868 P005.1862;18868 P005.1891;19345 P005.1863;19029 P005.1913;19119 P005.1868;19519 P005.1\
    894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;19029 P005\
    .1914;19519 P005.1876;19119 P005.1898;19629 P005.1877;20809 P005.1909;20935 P005.1878;20836 P0\
    05.1899;20968 P005.1879;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 \
    P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At3
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (3031985) 67108864, degreeTerms% "04229 1;04230 -\
    1;17018 -1;17121 -1;17281 -1;17333 -1;19020 -1;19110 -1;19509 -1;19619 -1;19029 -1;19119 -1;19\
    519 -1;19629 -1;20809 -1;20836 -1;20935 -1;20968 -1;20111 -1;20151 -2;20430 -1;21092 -1;21112 \
    -2;21158 -1;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04230 P006.1924;17018 P005.1916;17121 P005.1864;17281 P005.1892;17333 P005.1865;19020 P005.190\
    6;19110 P005.1866;19509 P005.1893;19619 P005.1867;19029 P005.1913;19119 P005.1868;19519 P005.1\
    894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;20111 P005\
    .1917;20151 P005.1880;20151 P005.1900;20430 P005.1881;21092 P005.1910;21112 P005.1882;21112 P0\
    05.1901;21158 P005.1883;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 \
    P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3031985) 67108864, degreeTerms% "04229 1;04230 -\
    1;17018 -1;17281 -1;17121 -1;17333 -1;19020 -1;19509 -1;19110 -1;19619 -1;19029 -1;19519 -1;19\
    119 -1;19629 -1;20809 -1;20935 -1;20836 -1;20968 -1;20111 -1;20151 -2;20430 -1;21092 -1;21112 \
    -2;21158 -1;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04230 P006.1924;17018 P005.1916;17121 P005.1864;17281 P005.1892;17333 P005.1865;19020 P005.190\
    6;19110 P005.1866;19509 P005.1893;19619 P005.1867;19029 P005.1913;19119 P005.1868;19519 P005.1\
    894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;20111 P005\
    .1917;20151 P005.1880;20151 P005.1900;20430 P005.1881;21092 P005.1910;21112 P005.1882;21112 P0\
    05.1901;21158 P005.1883;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 \
    P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-111717) 16777216, degreeTerms% "00517 1;00518 -\
    1;01370 -1;01750 -1;02616 -1;03195 -2;02671 -1;03183 -1;03635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00518 P002.0757;01370 P002.0696;02616 P002.0697;02671 P002.0755;03183 P002.0699;01750 P002.070\
    0;03195 P002.0701;03195 P002.0754;03635 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-111717) 16777216, degreeTerms% "00517 1;00518 -\
    1;01370 -1;01750 -1;02671 -1;03195 -2;02616 -1;03183 -1;03635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00518 P002.0757;01370 P002.0696;02616 P002.0697;02671 P002.0755;03183 P002.0699;01750 P002.070\
    0;03195 P002.0701;03195 P002.0754;03635 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1837137) 33554432, degreeTerms% "00517 1;00522 \
    -1;01359 -1;02616 -1;02671 -1;03195 -1;01744 -1;03183 -2;03635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 P002.0757;01359 P002.0708;01744 P002.0709;02616 P002.0697;03183 P002.0699;02671 P002.070\
    5;03183 P002.0753;03195 P002.0701;03635 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1837137) 33554432, degreeTerms% "00517 1;00522 \
    -1;01359 -1;02671 -1;02616 -1;03195 -1;01744 -1;03183 -2;03635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 P002.0757;01359 P002.0708;01744 P002.0709;02616 P002.0697;03183 P002.0699;02671 P002.070\
    5;03183 P002.0753;03195 P002.0701;03635 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6088333) 33554432, degreeTerms% "01361 1;01365 \
    -1;04237 -1;04347 -1;06275 -1;06727 -1;06247 -1;06701 -1;09123 -1;09269 -1;07615 -1;07813 -1;1\
    0344 -1;10569 -1;10305 -1;10527 -1;11227 -1;11452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01365 P002.0708;04237 P002.0727;04347 P002.0712;06247 P002.0728;06701 P002.0714;06275 P002.072\
    9;06727 P002.0716;09123 P002.0730;09269 P002.0718;07615 P002.0731;07813 P002.0720;10305 P002.0\
    732;10527 P002.0722;10344 P002.0733;10569 P002.0724;11227 P002.0734;11452 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-54685) 33554432, degreeTerms% "01361 1;0137\
    0 -1;04096 -1;04347 -1;05564 -1;06727 -1;05536 -1;06701 -1;08387 -1;09269 -1;07267 -1;0781\
    3 -1;09936 -1;10569 -1;09901 -1;10527 -1;11044 -1;11452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01370 P002.0708;04096 P002.0711;04347 P002.0712;05536 P002.0713;06701 P002.0714;05564 P002.071\
    5;06727 P002.0716;08387 P002.0717;09269 P002.0718;07267 P002.0719;07813 P002.0720;09901 P002.0\
    721;10527 P002.0722;09936 P002.0723;10569 P002.0724;11044 P002.0725;11452 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (8206465) 67108864, degreeTerms% "01361 1;01363 \
    -1;05028 -1;06275 -1;05564 -1;06727 -1;07427 -1;09123 -1;08387 -1;09269 -1;09783 -1;10344 -1;0\
    9936 -1;10569 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01363 P002.0708;05028 P005.1766;05564 P002.0715;06275 P002.0729;06727 P002.0716;07427 P002.073\
    6;08387 P002.0717;09123 P002.0730;09269 P002.0718;09783 P002.0759;09936 P002.0723;10344 P002.0\
    733;10569 P002.0724;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3208925) 33554432, degreeTerms% "01361 1;01364 \
    -1;05010 -1;06247 -1;05536 -1;06701 -1;07427 -1;09123 -1;08387 -1;09269 -1;09755 -1;10305 -1;0\
    9901 -1;10527 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01364 P002.0708;05010 P002.0751;05536 P002.0713;06247 P002.0728;06701 P002.0714;07427 P002.073\
    6;08387 P002.0717;09123 P002.0730;09269 P002.0718;09755 P002.0758;09901 P002.0721;10305 P002.0\
    732;10527 P002.0722;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1956841) 67108864, degreeTerms% "01361 1;0\
    1362 -1;07062 -1;07615 -1;07267 -1;07813 -1;09783 -1;10344 -1;09936 -1;10569 -1;09755 -1;1\
    0305 -1;09901 -1;10527 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01362 P002.0708;07062 P002.0741;07267 P002.0719;07615 P002.0731;07813 P002.0720;09755 P002.075\
    8;09901 P002.0721;10305 P002.0732;10527 P002.0722;09783 P002.0759;09936 P002.0723;10344 P002.0\
    733;10569 P002.0724;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4819499) 67108864, degreeTerms% "04234 1;0\
    4237 -1;16036 -1;16093 -1;16938 -1;17242 -2;16950 -1;18869 -1;19346 -1;17122 -1;17334 -2;1\
    9112 -1;19621 -2;19117 -1;19627 -2;20837 -1;20969 -2;17282 -1;19517 -1;19511 -1;20936 -1;2\
    0152 -1;20431 -1;21114 -1;21159 -2;21119 -1;21220 -1;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04237 P006.1925;16036 P005.1856;16093 P005.1857;16938 P005.1858;17242 P005.1859;16950 P005.186\
    0;17242 P006.1926;18869 P005.1862;19346 P005.1863;17122 P005.1864;17334 P005.1865;19112 P005.1\
    866;19621 P005.1867;19117 P005.1868;19627 P005.1869;20837 P005.1870;20969 P005.1871;17282 P006\
    .1927;17334 P006.1928;19517 P005.1874;19627 P005.1875;19511 P005.1876;19621 P005.1877;20936 P0\
    06.1929;20969 P006.1930;20152 P005.1880;20431 P005.1881;21114 P005.1882;21159 P005.1883;21119 \
    P005.1884;21159 P006.1931;21220 P005.1886;21254 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4819499) 67108864, degreeTerms% "04234 1;0\
    4237 -1;16036 -1;16093 -1;16950 -1;17242 -2;16938 -1;18869 -1;19346 -1;17282 -1;17334 -2;1\
    9511 -1;19621 -2;19517 -1;19627 -2;20936 -1;20969 -2;17122 -1;19117 -1;19112 -1;20837 -1;2\
    0152 -1;20431 -1;21119 -1;21159 -2;21114 -1;21220 -1;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04237 P006.1925;16036 P005.1856;16093 P005.1857;16938 P005.1858;17242 P005.1859;16950 P005.186\
    0;17242 P006.1926;18869 P005.1862;19346 P005.1863;17122 P005.1864;17334 P005.1865;19112 P005.1\
    866;19621 P005.1867;19117 P005.1868;19627 P005.1869;20837 P005.1870;20969 P005.1871;17282 P006\
    .1927;17334 P006.1928;19517 P005.1874;19627 P005.1875;19511 P005.1876;19621 P005.1877;20936 P0\
    06.1929;20969 P006.1930;20152 P005.1880;20431 P005.1881;21114 P005.1882;21159 P005.1883;21119 \
    P005.1884;21159 P006.1931;21220 P005.1886;21254 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1829395) 33554432, degreeTerms% "04234 1;0\
    4236 -1;16863 -1;16938 -1;16950 -1;17242 -1;18833 -1;18869 -2;19346 -1;19022 -1;19112 -1;1\
    9511 -1;19621 -1;20810 -2;20837 -2;20936 -2;20969 -2;19027 -1;19517 -1;19117 -1;19627 -1;2\
    1094 -1;21114 -1;21119 -1;21159 -1;21183 -1;21220 -2;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04236 P006.1925;16863 P005.1904;16938 P005.1858;16950 P005.1889;17242 P005.1859;18833 P005.190\
    5;18869 P005.1862;18869 P006.1932;19346 P005.1863;19022 P005.1906;19112 P005.1866;19511 P005.1\
    893;19621 P005.1867;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;19027 P005\
    .1908;19517 P005.1874;19117 P005.1897;19627 P005.1875;20810 P006.1933;20936 P006.1929;20837 P0\
    06.1934;20969 P006.1930;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21183 \
    P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1829395) 33554432, degreeTerms% "04234 1;04236 \
    -1;16863 -1;16950 -1;16938 -1;17242 -1;18833 -1;18869 -2;19346 -1;19027 -1;19117 -1;19517 -1;1\
    9627 -1;20810 -2;20837 -2;20936 -2;20969 -2;19022 -1;19511 -1;19112 -1;19621 -1;21094 -1;2111\
    9 -1;21114 -1;21159 -1;21183 -1;21220 -2;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04236 P006.1925;16863 P005.1904;16938 P005.1858;16950 P005.1889;17242 P005.1859;18833 P005.190\
    5;18869 P005.1862;18869 P006.1932;19346 P005.1863;19022 P005.1906;19112 P005.1866;19511 P005.1\
    893;19621 P005.1867;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;19027 P005\
    .1908;19517 P005.1874;19117 P005.1897;19627 P005.1875;20810 P006.1933;20936 P006.1929;20837 P0\
    06.1934;20969 P006.1930;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21183 \
    P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (5565935) 67108864, degreeTerms% "04234 1;04235 -\
    1;17019 -1;17122 -1;17282 -1;17334 -1;19022 -1;19112 -1;19511 -1;19621 -1;19027 -1;19117 -1;19\
    517 -1;19627 -1;20810 -1;20837 -1;20936 -1;20969 -1;20112 -1;20152 -2;20431 -1;21094 -2;21114 \
    -2;21119 -2;21159 -2;21183 -1;21220 -2;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04235 P006.1925;17019 P005.1916;17122 P005.1864;17282 P005.1892;17334 P005.1865;19022 P005.190\
    6;19112 P005.1866;19511 P005.1893;19621 P005.1867;19027 P005.1913;19117 P005.1868;19517 P005.1\
    894;19627 P005.1869;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;20112 P005\
    .1917;20152 P005.1880;20152 P006.1936;20431 P005.1881;21094 P005.1910;21114 P005.1882;21119 P0\
    05.1901;21159 P005.1883;21094 P006.1937;21119 P005.1884;21114 P006.1922;21159 P006.1931;21183 \
    P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (5565935) 67108864, degreeTerms% "04234 1;04235 -\
    1;17019 -1;17282 -1;17122 -1;17334 -1;19027 -1;19517 -1;19117 -1;19627 -1;19022 -1;19511 -1;19\
    112 -1;19621 -1;20810 -1;20936 -1;20837 -1;20969 -1;20112 -1;20152 -2;20431 -1;21094 -2;21114 \
    -2;21119 -2;21159 -2;21183 -1;21220 -2;21254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04235 P006.1925;17019 P005.1916;17122 P005.1864;17282 P005.1892;17334 P005.1865;19022 P005.190\
    6;19112 P005.1866;19511 P005.1893;19621 P005.1867;19027 P005.1913;19117 P005.1868;19517 P005.1\
    894;19627 P005.1869;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;20112 P005\
    .1917;20152 P005.1880;20152 P006.1936;20431 P005.1881;21094 P005.1910;21114 P005.1882;21119 P0\
    05.1901;21159 P005.1883;21094 P006.1937;21119 P005.1884;21114 P006.1922;21159 P006.1931;21183 \
    P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4402067) 33554432, degreeTerms% "01398 1;01402 \
    -1;04244 -1;04358 -1;06310 -1;06752 -1;06324 -1;06758 -1;09140 -1;09295 -1;07586 -1;07773 -1;1\
    0331 -1;10611 -1;10338 -1;10618 -1;11240 -1;11465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01402 P002.0708;04244 P002.0760;04358 P002.0712;06310 P002.0728;06752 P002.0714;06324 P002.072\
    9;06758 P002.0716;09140 P002.0730;09295 P002.0718;07586 P002.0731;07773 P002.0720;10331 P002.0\
    732;10611 P002.0722;10338 P002.0748;10618 P002.0724;11240 P002.0734;11465 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (10154079) 67108864, degreeTerms% "01398 1;01407 \
    -1;04114 -1;04358 -1;05627 -1;06752 -1;05641 -1;06758 -1;08433 -1;09295 -1;07238 -1;07773 -1;0\
    9971 -1;10611 -1;09978 -1;10618 -1;11062 -1;11465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01407 P002.0708;04114 P002.0711;04358 P002.0712;05627 P002.0713;06752 P002.0714;05641 P002.071\
    5;06758 P002.0716;08433 P002.0717;09295 P002.0718;07238 P002.0719;07773 P002.0720;09971 P002.0\
    721;10611 P002.0722;09978 P002.0723;10618 P002.0724;11062 P002.0725;11465 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2784325) 67108864, degreeTerms% "01398 1;01401 -\
    1;05033 -1;06310 -1;05627 -1;06752 -1;07464 -1;09140 -1;08433 -1;09295 -1;09772 -1;10331 -1;09\
    971 -1;10611 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01401 P002.0708;05033 P002.0751;05627 P002.0713;06310 P002.0728;06752 P002.0714;07464 P002.073\
    6;08433 P002.0717;09140 P002.0730;09295 P002.0718;09772 P002.0737;09971 P002.0721;10331 P002.0\
    732;10611 P002.0722;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2314763) 33554432, degreeTerms% "01398 1;01400 -\
    1;05059 -1;06324 -1;05641 -1;06758 -1;07464 -1;09140 -1;08433 -1;09295 -1;09779 -1;10338 -1;09\
    978 -1;10618 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01400 P002.0708;05059 P002.0739;05641 P002.0715;06324 P002.0729;06758 P002.0716;07464 P002.073\
    6;08433 P002.0717;09140 P002.0730;09295 P002.0718;09779 P002.0750;09978 P002.0723;10338 P002.0\
    748;10618 P002.0724;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-6635875) 67108864, degreeTerms% "01398 1;01399 \
    -1;07029 -1;07586 -1;07238 -1;07773 -1;09772 -1;10331 -1;09971 -1;10611 -1;09779 -1;10338 -1;0\
    9978 -1;10618 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01399 P002.0708;07029 P002.0741;07238 P002.0719;07586 P002.0731;07773 P002.0720;09772 P002.073\
    7;09971 P002.0721;10331 P002.0732;10611 P002.0722;09779 P002.0750;09978 P002.0723;10338 P002.0\
    748;10618 P002.0724;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (6361153) 67108864, degreeTerms% "04238 1;04244 -\
    1;16037 -1;16094 -1;16939 -1;17243 -1;16952 -1;17248 -1;18870 -1;19347 -1;17120 -1;17332 -1;19\
    111 -1;19620 -1;19118 -1;19628 -1;20838 -1;20970 -1;17286 -1;17339 -1;19524 -1;19634 -1;19526 \
    -1;19636 -1;20940 -1;20975 -1;20150 -1;20425 -1;21113 -1;21160 -1;21120 -1;21164 -1;21221 -1;2\
    1255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04244 P005.1855;16037 P005.1856;16094 P005.1857;16939 P005.1858;17243 P005.1859;16952 P005.186\
    0;17248 P005.1861;18870 P005.1862;19347 P005.1863;17120 P005.1864;17332 P005.1865;19111 P005.1\
    866;19620 P005.1867;19118 P005.1868;19628 P005.1869;20838 P005.1870;20970 P005.1871;17286 P005\
    .1872;17339 P005.1873;19524 P005.1874;19634 P005.1875;19526 P005.1876;19636 P005.1877;20940 P0\
    05.1878;20975 P005.1879;20150 P005.1880;20425 P006.1938;21113 P005.1882;21160 P005.1883;21120 \
    P005.1884;21164 P005.1885;21221 P005.1886;21255 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5397679) 16777216, degreeTerms% "04238 1;04\
    243 -1;16040 -1;16094 -1;16955 -1;17243 -1;16956 -1;17248 -1;18874 -1;19347 -1;17280 -1;17\
    332 -1;19510 -1;19620 -1;19518 -1;19628 -1;20937 -1;20970 -1;17126 -1;17339 -1;19123 -1;19\
    634 -1;19125 -1;19636 -1;20842 -1;20975 -1;20145 -1;20425 -1;21124 -1;21160 -1;21126 -1;21\
    164 -1;21223 -1;21255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04243 P005.1855;16040 P005.1888;16094 P005.1857;16955 P005.1889;17243 P005.1859;16956 P005.189\
    0;17248 P005.1861;18874 P005.1891;19347 P005.1863;17280 P005.1892;17332 P005.1865;19510 P005.1\
    893;19620 P005.1867;19518 P005.1894;19628 P005.1869;20937 P005.1895;20970 P005.1871;17126 P005\
    .1896;17339 P005.1873;19123 P005.1897;19634 P005.1875;19125 P005.1898;19636 P005.1877;20842 P0\
    05.1899;20975 P005.1879;20145 P005.1900;20425 P006.1938;21124 P005.1901;21160 P005.1883;21126 \
    P006.1922;21164 P005.1885;21223 P005.1903;21255 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At1
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-20742565) 67108864, degreeTerms% "04238 1;\
    04242 -1;16864 -1;16939 -1;16955 -1;17243 -1;18834 -1;18870 -1;18874 -1;19347 -1;19021 -1;\
    19111 -1;19510 -1;19620 -1;20811 -1;20838 -1;20937 -1;20970 -1;19033 -1;19524 -1;19123 -1;\
    19634 -1;20813 -1;20940 -1;20842 -1;20975 -1;21093 -1;21113 -1;21124 -1;21160 -1;21184 -1;\
    21221 -1;21223 -1;21255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04242 P005.1855;16864 P005.1904;16939 P005.1858;16955 P005.1889;17243 P005.1859;18834 P005.190\
    5;18870 P005.1862;18874 P005.1891;19347 P005.1863;19021 P005.1906;19111 P005.1866;19510 P005.1\
    893;19620 P005.1867;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;19033 P005\
    .1908;19524 P005.1874;19123 P005.1897;19634 P005.1875;20813 P005.1909;20940 P005.1878;20842 P0\
    05.1899;20975 P005.1879;21093 P005.1910;21113 P005.1882;21124 P005.1901;21160 P005.1883;21184 \
    P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-6441979) 33554432, degreeTerms% "04238 1;0\
    4241 -1;16869 -1;16952 -1;16956 -1;17248 -1;18834 -1;18870 -1;18874 -1;19347 -1;19028 -1;1\
    9118 -1;19518 -1;19628 -1;20811 -1;20838 -1;20937 -1;20970 -1;19035 -1;19526 -1;19125 -1;1\
    9636 -1;20813 -1;20940 -1;20842 -1;20975 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;2\
    1221 -1;21223 -1;21255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04241 P005.1855;16869 P005.1912;16952 P005.1860;16956 P005.1890;17248 P005.1861;18834 P005.190\
    5;18870 P005.1862;18874 P005.1891;19347 P005.1863;19028 P005.1913;19118 P005.1868;19518 P005.1\
    894;19628 P005.1869;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;19035 P005\
    .1914;19526 P005.1876;19125 P005.1898;19636 P005.1877;20813 P005.1909;20940 P005.1878;20842 P0\
    05.1899;20975 P005.1879;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 \
    P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1297563) 16777216, degreeTerms% "04238 1;04\
    240 -1;17017 -1;17120 -1;17280 -1;17332 -1;19021 -1;19111 -1;19510 -1;19620 -1;19028 -1;19\
    118 -1;19518 -1;19628 -1;20811 -1;20838 -1;20937 -1;20970 -1;20106 -1;20150 -1;20145 -1;20\
    425 -1;21093 -1;21113 -1;21124 -1;21160 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;21\
    221 -1;21223 -1;21255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04240 P005.1855;17017 P005.1916;17120 P005.1864;17280 P005.1892;17332 P005.1865;19021 P005.190\
    6;19111 P005.1866;19510 P005.1893;19620 P005.1867;19028 P005.1913;19118 P005.1868;19518 P005.1\
    894;19628 P005.1869;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;20106 P006\
    .1939;20150 P005.1880;20145 P005.1900;20425 P006.1938;21093 P005.1910;21113 P005.1882;21124 P0\
    05.1901;21160 P005.1883;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 \
    P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (4740397) 33554432, degreeTerms% "04238 1;04\
    239 -1;17023 -1;17286 -1;17126 -1;17339 -1;19033 -1;19524 -1;19123 -1;19634 -1;19035 -1;19\
    526 -1;19125 -1;19636 -1;20813 -1;20940 -1;20842 -1;20975 -1;20106 -1;20150 -1;20145 -1;20\
    425 -1;21093 -1;21113 -1;21124 -1;21160 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;21\
    221 -1;21223 -1;21255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04239 P005.1855;17023 P005.1918;17286 P005.1872;17126 P005.1896;17339 P005.1873;19033 P005.190\
    8;19524 P005.1874;19123 P005.1897;19634 P005.1875;19035 P005.1914;19526 P005.1876;19125 P005.1\
    898;19636 P005.1877;20813 P005.1909;20940 P005.1878;20842 P005.1899;20975 P005.1879;20106 P006\
    .1939;20150 P005.1880;20145 P005.1900;20425 P006.1938;21093 P005.1910;21113 P005.1882;21124 P0\
    05.1901;21160 P005.1883;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 \
    P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1659999) 33554432, degreeTerms% "01379 1;01386 \
    -1;04102 -1;04352 -1;05620 -2;06745 -2;08420 -1;09275 -1;07219 -1;07753 -1;09950 -2;10583 -2;1\
    1050 -1;11458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01386 P002.0708;04102 P002.0711;04352 P002.0712;05620 P002.0713;06745 P002.0714;05620 P002.071\
    5;06745 P002.0716;08420 P002.0717;09275 P002.0718;07219 P002.0719;07753 P002.0720;09950 P002.0\
    721;10583 P002.0722;09950 P002.0723;10583 P002.0724;11050 P002.0725;11458 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1181989) 33554432, degreeTerms% "01379 1;0\
    1382 -1;04249 -1;04352 -1;06303 -2;06745 -2;09128 -1;09275 -1;07568 -1;07753 -1;10312 -2;1\
    0583 -2;11233 -1;11458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01382 P002.0708;04249 P002.0727;04352 P002.0712;06303 P002.0728;06745 P002.0714;06303 P002.072\
    9;06745 P002.0716;09128 P005.1853;09275 P002.0718;07568 P002.0731;07753 P002.0720;10312 P002.0\
    732;10583 P002.0722;10312 P002.0748;10583 P002.0724;11233 P002.0734;11458 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02864
end
end

/- ENReplay.Batches.Degree.B0045 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (665461) 16777216, degreeTerms% "01379 1;0138\
    1 -1;05048 -1;05620 -1;06303 -1;06745 -1;07470 -1;08420 -1;09128 -1;09275 -1;09763 -1;0995\
    0 -1;10312 -1;10583 -1;10959 -1;11050 -1;11233 -1;11458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01381 P002.0745;05048 P002.0735;05620 P002.0713;06303 P002.0728;06745 P002.0714;07470 P005.185\
    4;08420 P002.0717;09128 P005.1853;09275 P002.0718;09763 P002.0749;09950 P002.0721;10312 P002.0\
    732;10583 P002.0722;10959 P002.0747;11050 P002.0725;11233 P002.0734;11458 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (665461) 16777216, degreeTerms% "01379 1;0138\
    1 -1;05048 -1;05620 -1;06303 -1;06745 -1;07470 -1;08420 -1;09128 -1;09275 -1;09763 -1;0995\
    0 -1;10312 -1;10583 -1;10959 -1;11050 -1;11233 -1;11458 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2234535) 33554432, degreeTerms% "01379 1;01380 \
    -1;07015 -1;07219 -1;07568 -1;07753 -1;09763 -2;09950 -2;10312 -2;10583 -2;10959 -1;11050 -1;1\
    1233 -1;11458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01380 P002.0708;07015 P002.0741;07219 P002.0719;07568 P002.0731;07753 P002.0720;09763 P002.074\
    9;09950 P002.0721;10312 P002.0732;10583 P002.0722;09763 P002.0750;09950 P002.0723;10312 P002.0\
    748;10583 P002.0724;10959 P002.0747;11050 P002.0725;11233 P002.0734;11458 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-11881155) 67108864, degreeTerms% "04245 1;0\
    4250 -1;16038 -1;16095 -1;16954 -2;17250 -2;18873 -1;19350 -1;17124 -1;17336 -1;19122 -2;1\
    9632 -2;20839 -1;20971 -1;17288 -1;17345 -1;19540 -2;19650 -2;20951 -1;20994 -1;20142 -1;2\
    0422 -1;21122 -2;21165 -2;21222 -1;21256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04250 P005.1855;16038 P005.1856;16095 P005.1857;16954 P005.1858;17250 P005.1859;16954 P005.186\
    0;17250 P005.1861;18873 P005.1862;19350 P005.1863;17124 P005.1864;17336 P005.1865;19122 P005.1\
    866;19632 P005.1867;19122 P005.1868;19632 P005.1869;20839 P005.1870;20971 P005.1871;17288 P005\
    .1872;17345 P005.1873;19540 P005.1874;19650 P005.1875;19540 P005.1876;19650 P005.1877;20951 P0\
    05.1878;20994 P005.1879;20142 P005.1880;20422 P005.1881;21122 P005.1882;21165 P005.1883;21122 \
    P005.1884;21165 P005.1885;21222 P005.1886;21256 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5837395) 67108864, degreeTerms% "04245 1;04249 \
    -1;16045 -1;16095 -1;16966 -2;17250 -2;18882 -1;19350 -1;17284 -1;17336 -1;19522 -2;19632 -2;2\
    0938 -1;20971 -1;17128 -1;17345 -1;19133 -2;19650 -2;20856 -1;20994 -1;20155 -1;20422 -1;2112\
    9 -2;21165 -2;21228 -1;21256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04249 P005.1855;16045 P005.1888;16095 P005.1857;16966 P005.1889;17250 P005.1859;16966 P005.189\
    0;17250 P005.1861;18882 P005.1891;19350 P005.1863;17284 P005.1892;17336 P005.1865;19522 P005.1\
    893;19632 P005.1867;19522 P005.1894;19632 P005.1869;20938 P005.1895;20971 P005.1871;17128 P005\
    .1896;17345 P005.1873;19133 P005.1897;19650 P005.1875;19133 P005.1898;19650 P005.1877;20856 P0\
    05.1899;20994 P005.1879;20155 P005.1900;20422 P005.1881;21129 P005.1901;21165 P005.1883;21129 \
    P006.1922;21165 P005.1885;21228 P005.1903;21256 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At1
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5201673) 67108864, degreeTerms% "04245 1;04\
    248 -1;16871 -1;16954 -1;16966 -1;17250 -1;18837 -1;18873 -1;18882 -1;19350 -1;19032 -1;19\
    122 -1;19522 -1;19632 -1;20812 -1;20839 -1;20938 -1;20971 -1;19043 -1;19540 -1;19133 -1;19\
    650 -1;20821 -1;20951 -1;20856 -1;20994 -1;21095 -1;21122 -1;21129 -1;21165 -1;21185 -1;21\
    222 -1;21228 -1;21256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04248 P006.1920;16871 P005.1904;16954 P005.1858;16966 P005.1889;17250 P005.1859;18837 P005.190\
    5;18873 P005.1862;18882 P005.1891;19350 P005.1863;19032 P005.1906;19122 P005.1866;19522 P005.1\
    893;19632 P005.1867;20812 P005.1907;20839 P005.1870;20938 P005.1895;20971 P005.1871;19043 P005\
    .1908;19540 P005.1874;19133 P005.1897;19650 P005.1875;20821 P005.1909;20951 P005.1878;20856 P0\
    05.1899;20994 P005.1879;21095 P005.1910;21122 P005.1882;21129 P005.1901;21165 P005.1883;21185 \
    P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5201673) 67108864, degreeTerms% "04245 1;04\
    248 -1;16871 -1;16954 -1;16966 -1;17250 -1;18837 -1;18873 -1;18882 -1;19350 -1;19032 -1;19\
    122 -1;19522 -1;19632 -1;20812 -1;20839 -1;20938 -1;20971 -1;19043 -1;19540 -1;19133 -1;19\
    650 -1;20821 -1;20951 -1;20856 -1;20994 -1;21095 -1;21122 -1;21129 -1;21165 -1;21185 -1;21\
    222 -1;21228 -1;21256 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2584109) 67108864, degreeTerms% "04245 1;04247 \
    -1;17021 -1;17124 -1;17284 -1;17336 -1;19032 -2;19122 -2;19522 -2;19632 -2;20812 -1;20839 -1;2\
    0938 -1;20971 -1;20103 -1;20142 -1;20155 -1;20422 -1;21095 -2;21122 -2;21129 -2;21165 -2;2118\
    5 -1;21222 -1;21228 -1;21256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04247 P005.1855;17021 P005.1916;17124 P005.1864;17284 P005.1892;17336 P005.1865;19032 P005.190\
    6;19122 P005.1866;19522 P005.1893;19632 P005.1867;19032 P005.1913;19122 P005.1868;19522 P005.1\
    894;19632 P005.1869;20812 P005.1907;20839 P005.1870;20938 P005.1895;20971 P005.1871;20103 P005\
    .1917;20142 P005.1880;20155 P005.1900;20422 P005.1881;21095 P005.1910;21122 P005.1882;21129 P0\
    05.1901;21165 P005.1883;21095 P006.1923;21122 P005.1884;21129 P006.1922;21165 P005.1885;21185 \
    P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3183877) 67108864, degreeTerms% "04245 1;04246 -\
    1;17025 -1;17288 -1;17128 -1;17345 -1;19043 -2;19540 -2;19133 -2;19650 -2;20821 -1;20951 -1;20\
    856 -1;20994 -1;20103 -1;20142 -1;20155 -1;20422 -1;21095 -2;21122 -2;21129 -2;21165 -2;21185 \
    -1;21222 -1;21228 -1;21256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04246 P005.1855;17025 P005.1918;17288 P005.1872;17128 P005.1896;17345 P005.1873;19043 P005.190\
    8;19540 P005.1874;19133 P005.1897;19650 P005.1875;19043 P005.1914;19540 P005.1876;19133 P005.1\
    898;19650 P005.1877;20821 P005.1909;20951 P005.1878;20856 P005.1899;20994 P005.1879;20103 P005\
    .1917;20142 P005.1880;20155 P005.1900;20422 P005.1881;21095 P005.1910;21122 P005.1882;21129 P0\
    05.1901;21165 P005.1883;21095 P006.1923;21122 P005.1884;21129 P006.1922;21165 P005.1885;21185 \
    P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At5
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (977279) 33554432, degreeTerms% "04251 1;0425\
    4 -1;16041 -1;16096 -1;16957 -2;17251 -2;18875 -1;19351 -1;17125 -1;17338 -2;19124 -2;1963\
    5 -4;20843 -1;20976 -2;17285 -1;19525 -2;20941 -1;20144 -1;20424 -1;21125 -2;21166 -2;2122\
    4 -1;21257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04254 P006.1924;16041 P005.1856;16096 P005.1857;16957 P005.1858;17251 P005.1859;16957 P005.186\
    0;17251 P005.1861;18875 P005.1862;19351 P005.1863;17125 P005.1864;17338 P005.1865;19124 P005.1\
    866;19635 P005.1867;19124 P005.1868;19635 P005.1869;20843 P005.1870;20976 P005.1871;17285 P005\
    .1872;17338 P005.1873;19525 P005.1874;19635 P005.1875;19525 P005.1876;19635 P005.1877;20941 P0\
    05.1878;20976 P005.1879;20144 P005.1880;20424 P005.1881;21125 P005.1882;21166 P005.1883;21125 \
    P005.1884;21166 P005.1885;21224 P005.1886;21257 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (977279) 33554432, degreeTerms% "04251 1;04254 -\
    1;16041 -1;16096 -1;16957 -2;17251 -2;18875 -1;19351 -1;17285 -1;17338 -2;19525 -2;19635 -4;20\
    941 -1;20976 -2;17125 -1;19124 -2;20843 -1;20144 -1;20424 -1;21125 -2;21166 -2;21224 -1;21257 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04254 P006.1924;16041 P005.1856;16096 P005.1857;16957 P005.1858;17251 P005.1859;16957 P005.186\
    0;17251 P005.1861;18875 P005.1862;19351 P005.1863;17125 P005.1864;17338 P005.1865;19124 P005.1\
    866;19635 P005.1867;19124 P005.1868;19635 P005.1869;20843 P005.1870;20976 P005.1871;17285 P005\
    .1872;17338 P005.1873;19525 P005.1874;19635 P005.1875;19525 P005.1876;19635 P005.1877;20941 P0\
    05.1878;20976 P005.1879;20144 P005.1880;20424 P005.1881;21125 P005.1882;21166 P005.1883;21125 \
    P005.1884;21166 P005.1885;21224 P005.1886;21257 P005.1887"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-16426957) 67108864, degreeTerms% "04251 1;\
    04253 -1;16872 -1;16957 -2;17251 -1;18838 -1;18875 -2;19351 -1;19034 -2;19124 -2;19525 -2;\
    19635 -2;20814 -2;20843 -2;20941 -2;20976 -2;21097 -1;21125 -2;21166 -1;21186 -1;21224 -2;\
    21257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04253 P006.1925;16872 P005.1904;16957 P005.1858;16957 P005.1889;17251 P005.1859;18838 P005.190\
    5;18875 P005.1862;18875 P005.1891;19351 P005.1863;19034 P005.1906;19124 P005.1866;19525 P005.1\
    893;19635 P005.1867;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;19034 P005\
    .1908;19525 P005.1874;19124 P005.1897;19635 P005.1875;20814 P005.1909;20941 P005.1878;20843 P0\
    05.1899;20976 P005.1879;21097 P005.1910;21125 P005.1882;21125 P005.1901;21166 P005.1883;21186 \
    P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-16426957) 67108864, degreeTerms% "04251 1;\
    04253 -1;16872 -1;16957 -2;17251 -1;18838 -1;18875 -2;19351 -1;19034 -2;19124 -2;19525 -2;\
    19635 -2;20814 -2;20843 -2;20941 -2;20976 -2;21097 -1;21125 -2;21166 -1;21186 -1;21224 -2;\
    21257 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (840855) 8388608, degreeTerms% "04251 1;0425\
    2 -1;17022 -1;17125 -1;17285 -1;17338 -1;19034 -2;19124 -2;19525 -2;19635 -2;20814 -1;2084\
    3 -1;20941 -1;20976 -1;20105 -1;20144 -2;20424 -1;21097 -2;21125 -4;21166 -2;21186 -1;2122\
    4 -2;21257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04252 P006.1924;17022 P005.1916;17125 P005.1864;17285 P005.1892;17338 P005.1865;19034 P005.190\
    6;19124 P005.1866;19525 P005.1893;19635 P005.1867;19034 P005.1913;19124 P005.1868;19525 P005.1\
    894;19635 P005.1869;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;20105 P005\
    .1917;20144 P005.1880;20144 P005.1900;20424 P005.1881;21097 P005.1910;21125 P005.1882;21125 P0\
    05.1901;21166 P005.1883;21097 P006.1923;21125 P005.1884;21125 P006.1922;21166 P005.1885;21186 \
    P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (840855) 8388608, degreeTerms% "04251 1;0425\
    2 -1;17022 -1;17285 -1;17125 -1;17338 -1;19034 -2;19525 -2;19124 -2;19635 -2;20814 -1;2094\
    1 -1;20843 -1;20976 -1;20105 -1;20144 -2;20424 -1;21097 -2;21125 -4;21166 -2;21186 -1;2122\
    4 -2;21257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04252 P006.1924;17022 P005.1916;17125 P005.1864;17285 P005.1892;17338 P005.1865;19034 P005.190\
    6;19124 P005.1866;19525 P005.1893;19635 P005.1867;19034 P005.1913;19124 P005.1868;19525 P005.1\
    894;19635 P005.1869;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;20105 P005\
    .1917;20144 P005.1880;20144 P005.1900;20424 P005.1881;21097 P005.1910;21125 P005.1882;21125 P0\
    05.1901;21166 P005.1883;21097 P006.1923;21125 P005.1884;21125 P006.1922;21166 P005.1885;21186 \
    P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-864435) 67108864, degreeTerms% "00537 1;00539 \
    -1;01460 -1;01758 -1;02804 -2;03285 -2;03534 -1;03652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00539 P003.0998;01460 P002.0776;01758 P002.0769;02804 P002.0777;03285 P002.0771;02804 P002.077\
    8;03285 P002.0773;03534 P002.0779;03652 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-864435) 67108864, degreeTerms% "00537 1;00539 -\
    1;01460 -1;01758 -1;02804 -2;03285 -2;03534 -1;03652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00539 P003.0998;01460 P002.0776;01758 P002.0769;02804 P002.0777;03285 P002.0771;02804 P002.077\
    8;03285 P002.0773;03534 P002.0779;03652 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-437173) 67108864, degreeTerms% "00537 1;00538 -\
    1;02212 -1;02804 -2;03285 -1;03268 -1;03534 -2;03652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00538 P001.0604;02212 P002.0780;02804 P002.0777;02804 P002.0770;03285 P002.0771;03268 P002.078\
    1;03534 P002.0779;03534 P002.0774;03652 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-437173) 67108864, degreeTerms% "00537 1;00538 -\
    1;02212 -1;02804 -2;03285 -1;03268 -1;03534 -2;03652 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-808011) 67108864, degreeTerms% "01453 1;01456 -\
    1;04258 -1;04375 -1;06408 -2;06815 -2;09182 -1;09362 -1;07630 -1;07871 -1;10416 -2;10731 -2;11\
    484 -1;11639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01456 P002.0776;04258 P002.0798;04375 P002.0783;06408 P002.0799;06815 P002.0785;06408 P002.080\
    0;06815 P002.0787;09182 P002.0801;09362 P002.0789;07630 P002.0802;07871 P002.0791;10416 P002.0\
    803;10731 P002.0793;10416 P002.0804;10731 P002.0795;11484 P002.0805;11639 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-338503) 16777216, degreeTerms% "01453 1;01460 -\
    1;04130 -1;04375 -1;05691 -2;06815 -2;08482 -1;09362 -1;07300 -1;07871 -1;10056 -2;10731 -2;11\
    304 -1;11639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01460 P002.0776;04130 P002.0782;04375 P002.0783;05691 P002.0784;06815 P002.0785;05691 P002.078\
    6;06815 P002.0787;08482 P002.0788;09362 P002.0789;07300 P002.0790;07871 P002.0791;10056 P002.0\
    792;10731 P002.0793;10056 P002.0794;10731 P002.0795;11304 P002.0796;11639 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-234541) 33554432, degreeTerms% "01453 1;01455 -\
    1;05266 -1;06408 -1;05691 -1;06815 -1;08395 -1;09182 -1;08482 -1;09362 -1;09804 -1;10416 -1;10\
    056 -1;10731 -1;11079 -1;11484 -1;11304 -1;11639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01455 P002.0806;05266 P002.0807;05691 P002.0784;06408 P002.0799;06815 P002.0785;08395 P002.080\
    8;08482 P002.0788;09182 P002.0801;09362 P002.0789;09804 P002.0809;10056 P002.0792;10416 P002.0\
    803;10731 P002.0793;11079 P002.0810;11304 P002.0796;11484 P002.0805;11639 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-234541) 33554432, degreeTerms% "01453 1;01455 -\
    1;05266 -1;06408 -1;05691 -1;06815 -1;08395 -1;09182 -1;08482 -1;09362 -1;09804 -1;10416 -1;10\
    056 -1;10731 -1;11079 -1;11484 -1;11304 -1;11639 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-545349) 67108864, degreeTerms% "01453 1;01454 -\
    1;07101 -1;07630 -1;07300 -1;07871 -1;09804 -2;10416 -2;10056 -2;10731 -2;11079 -1;11484 -1;11\
    304 -1;11639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01454 P002.0776;07101 P002.0811;07300 P002.0790;07630 P002.0802;07871 P002.0791;09804 P002.080\
    9;10056 P002.0792;10416 P002.0803;10731 P002.0793;09804 P002.0812;10056 P002.0794;10416 P002.0\
    804;10731 P002.0795;11079 P002.0810;11304 P002.0796;11484 P002.0805;11639 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-289759) 67108864, degreeTerms% "04255 1;04258 -\
    1;16046 -1;16097 -1;16969 -2;17254 -2;18886 -1;19355 -1;17135 -1;17352 -2;19143 -2;19660 -4;20\
    857 -1;20995 -2;17296 -1;19550 -2;20953 -1;20166 -1;20436 -1;21131 -2;21258 -2;21333 -1;21375 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04258 P006.1940;16046 P006.1941;16097 P006.1942;16969 P006.1943;17254 P006.1944;16969 P006.194\
    5;17254 P006.1946;18886 P006.1947;19355 P006.1948;17135 P006.1949;17352 P006.1950;19143 P006.1\
    951;19660 P006.1952;19143 P006.1953;19660 P006.1954;20857 P006.1955;20995 P006.1956;17296 P006\
    .1957;17352 P006.1958;19550 P006.1959;19660 P006.1960;19550 P006.1961;19660 P006.1962;20953 P0\
    06.1963;20995 P006.1964;20166 P006.1965;20436 P006.1966;21131 P006.1967;21258 P006.1968;21131 \
    P006.1969;21258 P006.1970;21333 P006.1971;21375 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-289759) 67108864, degreeTerms% "04255 1;04258 -\
    1;16046 -1;16097 -1;16969 -2;17254 -2;18886 -1;19355 -1;17296 -1;17352 -2;19550 -2;19660 -4;20\
    953 -1;20995 -2;17135 -1;19143 -2;20857 -1;20166 -1;20436 -1;21131 -2;21258 -2;21333 -1;21375 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04258 P006.1940;16046 P006.1941;16097 P006.1942;16969 P006.1943;17254 P006.1944;16969 P006.194\
    5;17254 P006.1946;18886 P006.1947;19355 P006.1948;17135 P006.1949;17352 P006.1950;19143 P006.1\
    951;19660 P006.1952;19143 P006.1953;19660 P006.1954;20857 P006.1955;20995 P006.1956;17296 P006\
    .1957;17352 P006.1958;19550 P006.1959;19660 P006.1960;19550 P006.1961;19660 P006.1962;20953 P0\
    06.1963;20995 P006.1964;20166 P006.1965;20436 P006.1966;21131 P006.1967;21258 P006.1968;21131 \
    P006.1969;21258 P006.1970;21333 P006.1971;21375 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-331577) 67108864, degreeTerms% "04255 1;04257 \
    -1;16875 -1;16969 -2;17254 -1;18842 -1;18886 -2;19355 -1;19053 -2;19143 -2;19550 -2;19660 -2;2\
    0823 -2;20857 -2;20953 -2;20995 -2;21100 -1;21131 -2;21258 -1;21289 -1;21333 -2;21375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04257 P006.1973;16875 P006.1974;16969 P006.1943;16969 P006.1975;17254 P006.1944;18842 P006.197\
    6;18886 P006.1947;18886 P006.1977;19355 P006.1948;19053 P006.1978;19143 P006.1951;19550 P006.1\
    979;19660 P006.1952;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;19053 P006\
    .1982;19550 P006.1959;19143 P006.1983;19660 P006.1960;20823 P006.1984;20953 P006.1963;20857 P0\
    06.1985;20995 P006.1964;21100 P006.1986;21131 P006.1967;21131 P006.1987;21258 P006.1968;21289 \
    P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-331577) 67108864, degreeTerms% "04255 1;04257 \
    -1;16875 -1;16969 -2;17254 -1;18842 -1;18886 -2;19355 -1;19053 -2;19143 -2;19550 -2;19660 -2;2\
    0823 -2;20857 -2;20953 -2;20995 -2;21100 -1;21131 -2;21258 -1;21289 -1;21333 -2;21375 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-182637) 67108864, degreeTerms% "04255 1;04256 \
    -1;17032 -1;17135 -1;17296 -1;17352 -1;19053 -2;19143 -2;19550 -2;19660 -2;20823 -1;20857 -1;2\
    0953 -1;20995 -1;20117 -1;20166 -2;20436 -1;21100 -2;21131 -4;21258 -2;21289 -1;21333 -2;2137\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04256 P006.1940;17032 P006.1990;17135 P006.1949;17296 P006.1991;17352 P006.1950;19053 P006.197\
    8;19143 P006.1951;19550 P006.1979;19660 P006.1952;19053 P006.1992;19143 P006.1953;19550 P006.1\
    993;19660 P006.1954;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;20117 P006\
    .1994;20166 P006.1965;20166 P006.1995;20436 P006.1966;21100 P006.1986;21131 P006.1967;21131 P0\
    06.1987;21258 P006.1968;21100 P006.1996;21131 P006.1969;21131 P006.1997;21258 P006.1970;21289 \
    P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-182637) 67108864, degreeTerms% "04255 1;04256 \
    -1;17032 -1;17296 -1;17135 -1;17352 -1;19053 -2;19550 -2;19143 -2;19660 -2;20823 -1;20953 -1;2\
    0857 -1;20995 -1;20117 -1;20166 -2;20436 -1;21100 -2;21131 -4;21258 -2;21289 -1;21333 -2;2137\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04256 P006.1940;17032 P006.1990;17135 P006.1949;17296 P006.1991;17352 P006.1950;19053 P006.197\
    8;19143 P006.1951;19550 P006.1979;19660 P006.1952;19053 P006.1992;19143 P006.1953;19550 P006.1\
    993;19660 P006.1954;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;20117 P006\
    .1994;20166 P006.1965;20166 P006.1995;20436 P006.1966;21100 P006.1986;21131 P006.1967;21131 P0\
    06.1987;21258 P006.1968;21100 P006.1996;21131 P006.1969;21131 P006.1997;21258 P006.1970;21289 \
    P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (262769) 67108864, degreeTerms% "00566 1;00573 -\
    1;01481 -1;01773 -1;02817 -1;03305 -1;02859 -1;03321 -1;03559 -1;03684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00573 P001.0478;01481 P002.0776;01773 P002.0769;02817 P002.0817;03305 P002.0771;02859 P002.077\
    8;03321 P002.0773;03559 P002.0813;03684 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (298393) 67108864, degreeTerms% "00566 1;00569 -\
    1;01518 -1;01773 -1;02880 -1;03305 -1;02901 -1;03321 -1;03580 -1;03684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00569 P001.0478;01518 P002.0768;01773 P002.0769;02880 P002.0770;03305 P002.0771;02901 P002.077\
    2;03321 P002.0773;03580 P002.0774;03684 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (105489) 33554432, degreeTerms% "00566 1;0056\
    8 -1;02099 -1;02817 -1;02880 -1;03305 -1;03205 -1;03559 -1;03580 -1;03684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00568 P001.0478;02099 P002.0780;02817 P002.0817;02880 P002.0770;03305 P002.0771;03205 P002.078\
    1;03559 P002.0813;03580 P002.0774;03684 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-230865) 8388608, degreeTerms% "00566 1;0056\
    7 -1;02231 -1;02859 -1;02901 -1;03321 -1;03205 -1;03559 -1;03580 -1;03684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00567 P001.0478;02231 P002.0814;02859 P002.0778;02901 P002.0772;03321 P002.0773;03205 P002.078\
    1;03559 P002.0813;03580 P002.0774;03684 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-371237) 67108864, degreeTerms% "01509 1;01513 -\
    1;04265 -1;04392 -1;06436 -1;06841 -1;06450 -1;06847 -1;09208 -1;09393 -1;07643 -1;07903 -1;10\
    451 -1;10771 -1;10458 -1;10778 -1;11522 -1;11677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01513 P002.0776;04265 P002.0818;04392 P002.0783;06436 P002.0799;06841 P002.0785;06450 P002.080\
    0;06847 P002.0787;09208 P002.0801;09393 P002.0789;07643 P002.0819;07903 P002.0791;10451 P002.0\
    803;10771 P002.0793;10458 P002.0804;10778 P002.0795;11522 P002.0805;11677 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-358491) 67108864, degreeTerms% "01509 1;01518 -\
    1;04148 -1;04392 -1;05724 -1;06841 -1;05731 -1;06847 -1;08505 -1;09393 -1;07318 -1;07903 -1;10\
    089 -1;10771 -1;10096 -1;10778 -1;11337 -1;11677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01518 P002.0776;04148 P002.0782;04392 P002.0783;05724 P002.0784;06841 P002.0785;05731 P002.078\
    6;06847 P002.0787;08505 P002.0788;09393 P002.0789;07318 P002.0790;07903 P002.0791;10089 P002.0\
    792;10771 P002.0793;10096 P002.0794;10778 P002.0795;11337 P002.0796;11677 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-766969) 33554432, degreeTerms% "01509 1;01512 -\
    1;05287 -1;06436 -1;05724 -1;06841 -1;08407 -1;09208 -1;08505 -1;09393 -1;09832 -1;10451 -1;10\
    089 -1;10771 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01512 P002.0776;05287 P002.0807;05724 P002.0784;06436 P002.0799;06841 P002.0785;08407 P002.080\
    8;08505 P002.0788;09208 P002.0801;09393 P002.0789;09832 P002.0809;10089 P002.0792;10451 P002.0\
    803;10771 P002.0793;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-809241) 67108864, degreeTerms% "01509 1;01511 -\
    1;05301 -1;06450 -1;05731 -1;06847 -1;08407 -1;09208 -1;08505 -1;09393 -1;09839 -1;10458 -1;10\
    096 -1;10778 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01511 P002.0776;05301 P002.0816;05731 P002.0786;06450 P002.0800;06847 P002.0787;08407 P002.080\
    8;08505 P002.0788;09208 P002.0801;09393 P002.0789;09839 P002.0812;10096 P002.0794;10458 P002.0\
    804;10778 P002.0795;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-272295) 33554432, degreeTerms% "01509 1;01510 -\
    1;07121 -1;07643 -1;07318 -1;07903 -1;09832 -1;10451 -1;10089 -1;10771 -1;09839 -1;10458 -1;10\
    096 -1;10778 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01510 P002.0776;07121 P002.0811;07318 P002.0790;07643 P002.0819;07903 P002.0791;09832 P002.080\
    9;10089 P002.0792;10451 P002.0803;10771 P002.0793;09839 P002.0812;10096 P002.0794;10458 P002.0\
    804;10778 P002.0795;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-992441) 67108864, degreeTerms% "01472 1;01481 -\
    1;04136 -1;04381 -1;05696 -1;06822 -1;05710 -1;06828 -1;08492 -1;09374 -1;07312 -1;07890 -1;10\
    068 -1;10743 -1;10082 -1;10757 -1;11311 -1;11646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01481 P002.0776;04136 P002.0782;04381 P002.0783;05696 P002.0823;06822 P002.0785;05710 P002.078\
    6;06828 P002.0787;08492 P002.0815;09374 P002.0789;07312 P002.0790;07890 P002.0791;10068 P002.0\
    792;10743 P002.0793;10082 P002.0794;10757 P002.0795;11311 P002.0796;11646 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-230003) 33554432, degreeTerms% "01472 1;01476 -\
    1;04264 -1;04381 -1;06415 -1;06822 -1;06422 -1;06828 -1;09189 -1;09374 -1;07642 -1;07890 -1;10\
    423 -1;10743 -1;10437 -1;10757 -1;11491 -1;11646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01476 P002.0776;04264 P002.0798;04381 P002.0783;06415 P002.0799;06822 P002.0785;06422 P002.080\
    0;06828 P002.0787;09189 P002.0801;09374 P002.0789;07642 P002.0802;07890 P002.0791;10423 P002.0\
    803;10743 P002.0793;10437 P002.0804;10757 P002.0795;11491 P002.0805;11646 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-146807) 8388608, degreeTerms% "01472 1;0147\
    5 -1;05224 -1;05696 -1;06415 -1;06822 -1;08353 -1;08492 -1;09189 -1;09374 -1;09811 -1;1006\
    8 -1;10423 -1;10743 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01475 P002.0776;05224 P002.0807;05696 P002.0823;06415 P002.0799;06822 P002.0785;08353 P002.080\
    8;08492 P002.0815;09189 P002.0801;09374 P002.0789;09811 P002.0809;10068 P002.0792;10423 P002.0\
    803;10743 P002.0793;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-386965) 67108864, degreeTerms% "01472 1;01474 \
    -1;05273 -1;05710 -1;06422 -1;06828 -1;08353 -1;08492 -1;09189 -1;09374 -1;09825 -1;10082 -1;1\
    0437 -1;10757 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01474 P002.0776;05273 P002.0816;05710 P002.0786;06422 P002.0800;06828 P002.0787;08353 P002.080\
    8;08492 P002.0815;09189 P002.0801;09374 P002.0789;09825 P002.0812;10082 P002.0794;10437 P002.0\
    804;10757 P002.0795;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2651991) 67108864, degreeTerms% "01472 1;0\
    1473 -1;07114 -1;07312 -1;07642 -1;07890 -1;09811 -1;10068 -1;10423 -1;10743 -1;09825 -1;1\
    0082 -1;10437 -1;10757 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01473 P002.0776;07114 P002.0811;07312 P002.0790;07642 P002.0802;07890 P002.0791;09811 P002.080\
    9;10068 P002.0792;10423 P002.0803;10743 P002.0793;09825 P002.0812;10082 P002.0794;10437 P002.0\
    804;10757 P002.0795;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-60739) 67108864, degreeTerms% "04259 1;04265 -\
    1;16047 -1;16098 -1;16970 -1;17255 -1;16972 -1;17256 -1;18888 -1;19357 -1;17137 -1;17354 -1;19\
    145 -1;19662 -1;19146 -1;19663 -1;20859 -1;20997 -1;17300 -1;17358 -1;19555 -1;19666 -1;19557 \
    -1;19668 -1;20957 -1;21000 -1;20169 -1;20439 -1;21133 -1;21260 -1;21135 -1;21262 -1;21334 -1;2\
    1376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04265 P006.1998;16047 P006.1941;16098 P006.1942;16970 P006.1943;17255 P006.1944;16972 P006.194\
    5;17256 P006.1946;18888 P006.1947;19357 P006.1948;17137 P006.1949;17354 P006.1950;19145 P006.1\
    951;19662 P006.1952;19146 P006.1953;19663 P006.1954;20859 P006.1955;20997 P006.1956;17300 P006\
    .1957;17358 P006.1958;19555 P006.1959;19666 P006.1960;19557 P006.1961;19668 P006.1962;20957 P0\
    06.1963;21000 P006.1964;20169 P006.1965;20439 P006.1966;21133 P006.1967;21260 P006.1968;21135 \
    P006.1969;21262 P006.1970;21334 P006.1971;21376 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (692931) 67108864, degreeTerms% "04259 1;04264 -\
    1;16049 -1;16098 -1;16974 -1;17255 -1;16975 -1;17256 -1;18890 -1;19357 -1;17297 -1;17354 -1;19\
    551 -1;19662 -1;19552 -1;19663 -1;20954 -1;20997 -1;17140 -1;17358 -1;19148 -1;19666 -1;19150 \
    -1;19668 -1;20861 -1;21000 -1;20171 -1;20439 -1;21136 -1;21260 -1;21138 -1;21262 -1;21336 -1;2\
    1376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04264 P006.1998;16049 P006.1999;16098 P006.1942;16974 P006.1975;17255 P006.1944;16975 P006.200\
    0;17256 P006.1946;18890 P006.1977;19357 P006.1948;17297 P006.1991;17354 P006.1950;19551 P006.1\
    979;19662 P006.1952;19552 P006.1993;19663 P006.1954;20954 P006.1981;20997 P006.1956;17140 P006\
    .2001;17358 P006.1958;19148 P006.1983;19666 P006.1960;19150 P006.2002;19668 P006.1962;20861 P0\
    06.1985;21000 P006.1964;20171 P006.1995;20439 P006.1966;21136 P006.1987;21260 P006.1968;21138 \
    P006.1997;21262 P006.1970;21336 P006.1989;21376 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-568045) 67108864, degreeTerms% "04259 1;04\
    263 -1;16876 -1;16970 -1;16974 -1;17255 -1;18843 -1;18888 -1;18890 -1;19357 -1;19054 -1;19\
    145 -1;19551 -1;19662 -1;20824 -1;20859 -1;20954 -1;20997 -1;19057 -1;19555 -1;19148 -1;19\
    666 -1;20826 -1;20957 -1;20861 -1;21000 -1;21101 -1;21133 -1;21136 -1;21260 -1;21290 -1;21\
    334 -1;21336 -1;21376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04263 P006.1998;16876 P006.1974;16970 P006.1943;16974 P006.1975;17255 P006.1944;18843 P006.197\
    6;18888 P006.1947;18890 P006.1977;19357 P006.1948;19054 P006.1978;19145 P006.1951;19551 P006.1\
    979;19662 P006.1952;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;19057 P006\
    .1982;19555 P006.1959;19148 P006.1983;19666 P006.1960;20826 P006.1984;20957 P006.1963;20861 P0\
    06.1985;21000 P006.1964;21101 P006.1986;21133 P006.1967;21136 P006.1987;21260 P006.1968;21290 \
    P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-65805) 16777216, degreeTerms% "04259 1;04262 -\
    1;16877 -1;16972 -1;16975 -1;17256 -1;18843 -1;18888 -1;18890 -1;19357 -1;19055 -1;19146 -1;19\
    552 -1;19663 -1;20824 -1;20859 -1;20954 -1;20997 -1;19059 -1;19557 -1;19150 -1;19668 -1;20826 \
    -1;20957 -1;20861 -1;21000 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;21334 -1;21336 -1;2\
    1376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04262 P006.1998;16877 P006.2003;16972 P006.1945;16975 P006.2000;17256 P006.1946;18843 P006.197\
    6;18888 P006.1947;18890 P006.1977;19357 P006.1948;19055 P006.1992;19146 P006.1953;19552 P006.1\
    993;19663 P006.1954;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;19059 P006\
    .2004;19557 P006.1961;19150 P006.2002;19668 P006.1962;20826 P006.1984;20957 P006.1963;20861 P0\
    06.1985;21000 P006.1964;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 \
    P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (879679) 67108864, degreeTerms% "04259 1;0426\
    1 -1;17033 -1;17137 -1;17297 -1;17354 -1;19054 -1;19145 -1;19551 -1;19662 -1;19055 -1;1914\
    6 -1;19552 -1;19663 -1;20824 -1;20859 -1;20954 -1;20997 -1;20119 -1;20169 -1;20171 -1;2043\
    9 -1;21101 -1;21133 -1;21136 -1;21260 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;2133\
    4 -1;21336 -1;21376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04261 P006.1998;17033 P006.1990;17137 P006.1949;17297 P006.1991;17354 P006.1950;19054 P006.197\
    8;19145 P006.1951;19551 P006.1979;19662 P006.1952;19055 P006.1992;19146 P006.1953;19552 P006.1\
    993;19663 P006.1954;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;20119 P006\
    .1994;20169 P006.1965;20171 P006.1995;20439 P006.1966;21101 P006.1986;21133 P006.1967;21136 P0\
    06.1987;21260 P006.1968;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 \
    P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (45543) 16777216, degreeTerms% "04259 1;0426\
    0 -1;17036 -1;17300 -1;17140 -1;17358 -1;19057 -1;19555 -1;19148 -1;19666 -1;19059 -1;1955\
    7 -1;19150 -1;19668 -1;20826 -1;20957 -1;20861 -1;21000 -1;20119 -1;20169 -1;20171 -1;2043\
    9 -1;21101 -1;21133 -1;21136 -1;21260 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;2133\
    4 -1;21336 -1;21376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04260 P006.1998;17036 P006.2005;17300 P006.1957;17140 P006.2001;17358 P006.1958;19057 P006.198\
    2;19555 P006.1959;19148 P006.1983;19666 P006.1960;19059 P006.2004;19557 P006.1961;19150 P006.2\
    002;19668 P006.1962;20826 P006.1984;20957 P006.1963;20861 P006.1985;21000 P006.1964;20119 P006\
    .1994;20169 P006.1965;20171 P006.1995;20439 P006.1966;21101 P006.1986;21133 P006.1967;21136 P0\
    06.1987;21260 P006.1968;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 \
    P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-28625) 8388608, degreeTerms% "01490 1;01497 -1;\
    04142 -1;04386 -1;05717 -2;06834 -2;08498 -1;09380 -1;07306 -1;07883 -1;10075 -2;10750 -2;1131\
    7 -1;11652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01497 P002.0776;04142 P002.0782;04386 P002.0783;05717 P002.0784;06834 P002.0785;05717 P002.078\
    6;06834 P002.0787;08498 P002.0788;09380 P002.0789;07306 P002.0790;07883 P002.0791;10075 P002.0\
    792;10750 P002.0793;10075 P002.0794;10750 P002.0795;11317 P002.0796;11652 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-222537) 67108864, degreeTerms% "01490 1;01493 -\
    1;04270 -1;04386 -1;06429 -2;06834 -2;09195 -1;09380 -1;07635 -1;07883 -1;10430 -2;10750 -2;11\
    497 -1;11652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01493 P002.0776;04270 P002.0798;04386 P002.0783;06429 P002.0799;06834 P002.0785;06429 P002.080\
    0;06834 P002.0787;09195 P002.0801;09380 P002.0789;07635 P002.0802;07883 P002.0791;10430 P002.0\
    803;10750 P002.0793;10430 P002.0804;10750 P002.0795;11497 P002.0805;11652 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-92337) 16777216, degreeTerms% "01490 1;0149\
    2 -1;05280 -1;05717 -1;06429 -1;06834 -1;08401 -1;08498 -1;09195 -1;09380 -1;09818 -1;1007\
    5 -1;10430 -1;10750 -1;11092 -1;11317 -1;11497 -1;11652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01492 P002.0806;05280 P002.0807;05717 P002.0784;06429 P002.0799;06834 P002.0785;08401 P002.080\
    8;08498 P002.0788;09195 P002.0801;09380 P002.0789;09818 P002.0809;10075 P002.0792;10430 P002.0\
    803;10750 P002.0793;11092 P002.0810;11317 P002.0796;11497 P002.0805;11652 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-92337) 16777216, degreeTerms% "01490 1;0149\
    2 -1;05280 -1;05717 -1;06429 -1;06834 -1;08401 -1;08498 -1;09195 -1;09380 -1;09818 -1;1007\
    5 -1;10430 -1;10750 -1;11092 -1;11317 -1;11497 -1;11652 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-370559) 67108864, degreeTerms% "01490 1;01491 -\
    1;07107 -1;07306 -1;07635 -1;07883 -1;09818 -2;10075 -2;10430 -2;10750 -2;11092 -1;11317 -1;11\
    497 -1;11652 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01491 P002.0776;07107 P002.0811;07306 P002.0790;07635 P002.0802;07883 P002.0791;09818 P002.080\
    9;10075 P002.0792;10430 P002.0803;10750 P002.0793;09818 P002.0812;10075 P002.0794;10430 P002.0\
    804;10750 P002.0795;11092 P002.0810;11317 P002.0796;11497 P002.0805;11652 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-47129) 33554432, degreeTerms% "04266 1;0427\
    1 -1;16048 -1;16099 -1;16973 -2;17257 -2;18889 -1;19358 -1;17138 -1;17355 -1;19147 -2;1966\
    4 -2;20860 -1;20998 -1;17299 -1;17357 -1;19556 -2;19667 -2;20958 -1;21001 -1;20168 -1;2043\
    8 -1;21134 -2;21261 -2;21335 -1;21377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04271 P006.1998;16048 P006.1941;16099 P006.1942;16973 P006.1943;17257 P006.1944;16973 P006.194\
    5;17257 P006.1946;18889 P006.1947;19358 P006.1948;17138 P006.1949;17355 P006.1950;19147 P006.1\
    951;19664 P006.1952;19147 P006.1953;19664 P006.1954;20860 P006.1955;20998 P006.1956;17299 P006\
    .1957;17357 P006.1958;19556 P006.1959;19667 P006.1960;19556 P006.1961;19667 P006.1962;20958 P0\
    06.1963;21001 P006.1964;20168 P006.1965;20438 P006.1966;21134 P006.1967;21261 P006.1968;21134 \
    P006.1969;21261 P006.1970;21335 P006.1971;21377 P006.1972"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-143063) 33554432, degreeTerms% "04266 1;04270 -\
    1;16050 -1;16099 -1;16976 -2;17257 -2;18891 -1;19358 -1;17298 -1;17355 -1;19553 -2;19664 -2;20\
    955 -1;20998 -1;17139 -1;17357 -1;19149 -2;19667 -2;20862 -1;21001 -1;20170 -1;20438 -1;21137 \
    -2;21261 -2;21337 -1;21377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04270 P006.1998;16050 P006.1999;16099 P006.1942;16976 P006.1975;17257 P006.1944;16976 P006.200\
    0;17257 P006.1946;18891 P006.1977;19358 P006.1948;17298 P006.1991;17355 P006.1950;19553 P006.1\
    979;19664 P006.1952;19553 P006.1993;19664 P006.1954;20955 P006.1981;20998 P006.1956;17139 P006\
    .2001;17357 P006.1958;19149 P006.1983;19667 P006.1960;19149 P006.2002;19667 P006.1962;20862 P0\
    06.1985;21001 P006.1964;20170 P006.1995;20438 P006.1966;21137 P006.1987;21261 P006.1968;21137 \
    P006.1997;21261 P006.1970;21337 P006.1989;21377 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (109073) 67108864, degreeTerms% "04266 1;0426\
    9 -1;16878 -1;16973 -1;16976 -1;17257 -1;18844 -1;18889 -1;18891 -1;19358 -1;19056 -1;1914\
    7 -1;19553 -1;19664 -1;20825 -1;20860 -1;20955 -1;20998 -1;19058 -1;19556 -1;19149 -1;1966\
    7 -1;20827 -1;20958 -1;20862 -1;21001 -1;21102 -1;21134 -1;21137 -1;21261 -1;21291 -1;2133\
    5 -1;21337 -1;21377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04269 P006.2006;16878 P006.1974;16973 P006.1943;16976 P006.1975;17257 P006.1944;18844 P006.197\
    6;18889 P006.1947;18891 P006.1977;19358 P006.1948;19056 P006.1978;19147 P006.1951;19553 P006.1\
    979;19664 P006.1952;20825 P006.1980;20860 P006.1955;20955 P006.1981;20998 P006.1956;19058 P006\
    .1982;19556 P006.1959;19149 P006.1983;19667 P006.1960;20827 P006.1984;20958 P006.1963;20862 P0\
    06.1985;21001 P006.1964;21102 P006.1986;21134 P006.1967;21137 P006.1987;21261 P006.1968;21291 \
    P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (109073) 67108864, degreeTerms% "04266 1;04269 -\
    1;16878 -1;16973 -1;16976 -1;17257 -1;18844 -1;18889 -1;18891 -1;19358 -1;19056 -1;19147 -1;19\
    553 -1;19664 -1;20825 -1;20860 -1;20955 -1;20998 -1;19058 -1;19556 -1;19149 -1;19667 -1;20827 \
    -1;20958 -1;20862 -1;21001 -1;21102 -1;21134 -1;21137 -1;21261 -1;21291 -1;21335 -1;21337 -1;2\
    1377 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-264495) 67108864, degreeTerms% "04266 1;04268 \
    -1;17034 -1;17138 -1;17298 -1;17355 -1;19056 -2;19147 -2;19553 -2;19664 -2;20825 -1;20860 -1;2\
    0955 -1;20998 -1;20118 -1;20168 -1;20170 -1;20438 -1;21102 -2;21134 -2;21137 -2;21261 -2;2129\
    1 -1;21335 -1;21337 -1;21377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04268 P006.1998;17034 P006.1990;17138 P006.1949;17298 P006.1991;17355 P006.1950;19056 P006.197\
    8;19147 P006.1951;19553 P006.1979;19664 P006.1952;19056 P006.1992;19147 P006.1953;19553 P006.1\
    993;19664 P006.1954;20825 P006.1980;20860 P006.1955;20955 P006.1981;20998 P006.1956;20118 P006\
    .1994;20168 P006.1965;20170 P006.1995;20438 P006.1966;21102 P006.1986;21134 P006.1967;21137 P0\
    06.1987;21261 P006.1968;21102 P006.1996;21134 P006.1969;21137 P006.1997;21261 P006.1970;21291 \
    P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (287165) 33554432, degreeTerms% "04266 1;04267 -\
    1;17035 -1;17299 -1;17139 -1;17357 -1;19058 -2;19556 -2;19149 -2;19667 -2;20827 -1;20958 -1;20\
    862 -1;21001 -1;20118 -1;20168 -1;20170 -1;20438 -1;21102 -2;21134 -2;21137 -2;21261 -2;21291 \
    -1;21335 -1;21337 -1;21377 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04267 P006.1998;17035 P006.2005;17299 P006.1957;17139 P006.2001;17357 P006.1958;19058 P006.198\
    2;19556 P006.1959;19149 P006.1983;19667 P006.1960;19058 P006.2004;19556 P006.1961;19149 P006.2\
    002;19667 P006.1962;20827 P006.1984;20958 P006.1963;20862 P006.1985;21001 P006.1964;20118 P006\
    .1994;20168 P006.1965;20170 P006.1995;20438 P006.1966;21102 P006.1986;21134 P006.1967;21137 P0\
    06.1987;21261 P006.1968;21102 P006.1996;21134 P006.1969;21137 P006.1997;21261 P006.1970;21291 \
    P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-131913) 8388608, degreeTerms% "00601 1;00608 -\
    1;01539 -1;01789 -1;02803 -1;03354 -1;02942 -1;03478 -1;03532 -1;03716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00608 P001.0478;01539 P002.0776;01789 P002.0769;02803 P002.0817;03354 P002.0771;02942 P002.082\
    0;03478 P002.0773;03532 P002.0835;03716 P002.0834"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-164815) 16777216, degreeTerms% "00601 1;00604 \
    -1;01676 -1;01789 -1;03032 -1;03354 -1;03074 -1;03478 -1;03614 -1;03716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00604 P001.0478;01676 P002.0768;01789 P002.0769;03032 P002.0821;03354 P002.0771;03074 P002.077\
    2;03478 P002.0773;03614 P002.0822;03716 P002.0834"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-15843) 1048576, degreeTerms% "00601 1;0060\
    3 -1;02041 -1;02803 -1;03032 -1;03354 -1;03097 -1;03532 -1;03614 -1;03716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00603 P001.0478;02041 P002.0780;02803 P002.0817;03032 P002.0821;03354 P002.0771;03097 P002.078\
    1;03532 P002.0835;03614 P002.0822;03716 P002.0834"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02928
end
end

/- ENReplay.Batches.Degree.B0046 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1309033) 67108864, degreeTerms% "00601 1;00602 \
    -1;02252 -1;02942 -1;03074 -1;03478 -1;03097 -1;03532 -1;03614 -1;03716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00602 P001.0478;02252 P002.0814;02942 P002.0820;03074 P002.0772;03478 P002.0773;03097 P002.078\
    1;03532 P002.0835;03614 P002.0822;03716 P002.0834"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-367385) 33554432, degreeTerms% "01667 1;01671 -\
    1;04278 -1;04440 -1;06590 -1;06971 -1;06639 -1;06997 -1;09323 -1;09473 -1;07684 -1;08046 -1;10\
    661 -1;10896 -1;10689 -1;10922 -1;11599 -1;11754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01671 P002.0776;04278 P002.0818;04440 P002.0783;06590 P002.0799;06971 P002.0785;06639 P002.080\
    0;06997 P002.0787;09323 P002.0801;09473 P002.0789;07684 P002.0819;08046 P002.0791;10661 P002.0\
    803;10896 P002.0793;10689 P002.0804;10922 P002.0795;11599 P002.0805;11754 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-35661) 4194304, degreeTerms% "01667 1;01676 -1;\
    04202 -1;04440 -1;05800 -1;06971 -1;05814 -1;06997 -1;08526 -1;09473 -1;07389 -1;08046 -1;1018\
    3 -1;10896 -1;10209 -1;10922 -1;11472 -1;11754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01676 P002.0776;04202 P002.0782;04440 P002.0783;05800 P002.0823;06971 P002.0785;05814 P002.078\
    6;06997 P002.0787;08526 P002.0815;09473 P002.0789;07389 P002.0790;08046 P002.0791;10183 P002.0\
    792;10896 P002.0793;10209 P002.0794;10922 P002.0795;11472 P002.0796;11754 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (260463) 67108864, degreeTerms% "01667 1;0167\
    0 -1;05371 -1;06590 -1;05800 -1;06971 -1;08441 -1;09323 -1;08526 -1;09473 -1;09986 -1;1066\
    1 -1;10183 -1;10896 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01670 P002.0776;05371 P002.0807;05800 P002.0823;06590 P002.0799;06971 P002.0785;08441 P002.080\
    8;08526 P002.0815;09323 P002.0801;09473 P002.0789;09986 P002.0809;10183 P002.0792;10661 P002.0\
    803;10896 P002.0793;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-847819) 67108864, degreeTerms% "01667 1;01669 -\
    1;05406 -1;06639 -1;05814 -1;06997 -1;08441 -1;09323 -1;08526 -1;09473 -1;10014 -1;10689 -1;10\
    209 -1;10922 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01669 P002.0776;05406 P002.0816;05814 P002.0786;06639 P002.0800;06997 P002.0787;08441 P002.080\
    8;08526 P002.0815;09323 P002.0801;09473 P002.0789;10014 P002.0812;10209 P002.0794;10689 P002.0\
    804;10922 P002.0795;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-575351) 67108864, degreeTerms% "01667 1;01668 -\
    1;07194 -1;07684 -1;07389 -1;08046 -1;09986 -1;10661 -1;10183 -1;10896 -1;10014 -1;10689 -1;10\
    209 -1;10922 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01668 P002.0776;07194 P002.0811;07389 P002.0790;07684 P002.0819;08046 P002.0791;09986 P002.080\
    9;10183 P002.0792;10661 P002.0803;10896 P002.0793;10014 P002.0812;10209 P002.0794;10689 P002.0\
    804;10922 P002.0795;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (45981) 16777216, degreeTerms% "01530 1;01539 -1;\
    04154 -1;04398 -1;05690 -1;06860 -1;05744 -1;06914 -1;08480 -1;09406 -1;07360 -1;07986 -1;1011\
    5 -1;10797 -1;10142 -1;10829 -1;11344 -1;11684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01539 P002.0776;04154 P002.0782;04398 P002.0783;05690 P002.0823;06860 P002.0785;05744 P002.082\
    4;06914 P002.0787;08480 P006.2007;09406 P006.2008;07360 P002.0790;07986 P002.0791;10115 P002.0\
    827;10797 P002.0828;10142 P002.0825;10829 P002.0826;11344 P002.0796;11684 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (267451) 33554432, degreeTerms% "01530 1;0153\
    4 -1;04277 -1;04398 -1;06464 -1;06860 -1;06513 -1;06914 -1;09222 -1;09406 -1;07683 -1;0798\
    6 -1;10479 -1;10797 -1;10584 -1;10829 -1;11529 -1;11684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01534 P002.0776;04277 P002.0798;04398 P002.0783;06464 P002.0799;06860 P002.0785;06513 P002.080\
    0;06914 P002.0787;09222 P002.0801;09406 P006.2008;07683 P002.0802;07986 P002.0791;10479 P002.0\
    803;10797 P002.0828;10584 P002.0804;10829 P002.0826;11529 P002.0805;11684 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (29675) 8388608, degreeTerms% "01530 1;01533 -1;0\
    5217 -1;05690 -1;06464 -1;06860 -1;08340 -1;08480 -1;09222 -1;09406 -1;09860 -1;10115 -1;1047\
    9 -1;10797 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01533 P002.0776;05217 P002.0807;05690 P002.0823;06464 P002.0799;06860 P002.0785;08340 P002.080\
    8;08480 P006.2007;09222 P002.0801;09406 P006.2008;09860 P002.0809;10115 P002.0827;10479 P002.0\
    803;10797 P002.0828;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (38711) 33554432, degreeTerms% "01530 1;01532 -1;\
    05308 -1;05744 -1;06513 -1;06914 -1;08340 -1;08480 -1;09222 -1;09406 -1;09951 -1;10142 -1;1058\
    4 -1;10829 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01532 P002.0776;05308 P002.0816;05744 P002.0824;06513 P002.0800;06914 P002.0787;08340 P002.080\
    8;08480 P006.2007;09222 P002.0801;09406 P006.2008;09951 P002.0812;10142 P002.0825;10584 P002.0\
    804;10829 P002.0826;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (360023) 67108864, degreeTerms% "01530 1;01531 -\
    1;07160 -1;07360 -1;07683 -1;07986 -1;09860 -1;10115 -1;10479 -1;10797 -1;09951 -1;10142 -1;10\
    584 -1;10829 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01531 P002.0776;07160 P002.0811;07360 P002.0790;07683 P002.0802;07986 P002.0791;09860 P002.080\
    9;10115 P002.0827;10479 P002.0803;10797 P002.0828;09951 P002.0812;10142 P002.0825;10584 P002.0\
    804;10829 P002.0826;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (661115) 67108864, degreeTerms% "04272 1;04278 -\
    1;16051 -1;16100 -1;16978 -1;17259 -1;16993 -1;17268 -1;18899 -1;19367 -1;17148 -1;17367 -1;19\
    162 -1;19681 -1;19170 -1;19690 -1;20865 -1;21004 -1;17317 -1;17387 -1;19590 -1;19711 -1;19599 \
    -1;19720 -1;20982 -1;21018 -1;20187 -1;20455 -1;21142 -1;21265 -1;21147 -1;21270 -1;21338 -1;2\
    1378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04278 P006.1998;16051 P006.1941;16100 P006.1942;16978 P006.1943;17259 P006.1944;16993 P006.194\
    5;17268 P006.1946;18899 P006.1947;19367 P006.1948;17148 P006.1949;17367 P006.1950;19162 P006.1\
    951;19681 P006.1952;19170 P006.1953;19690 P006.1954;20865 P006.1955;21004 P006.1956;17317 P006\
    .1957;17387 P006.1958;19590 P006.1959;19711 P006.1960;19599 P006.1961;19720 P006.1962;20982 P0\
    06.1963;21018 P006.1964;20187 P006.1965;20455 P006.1966;21142 P006.1967;21265 P006.1968;21147 \
    P006.2009;21270 P006.2010;21338 P006.1971;21378 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (123279) 67108864, degreeTerms% "04272 1;04277 -\
    1;16061 -1;16100 -1;17004 -1;17259 -1;17008 -1;17268 -1;18911 -1;19367 -1;17302 -1;17367 -1;19\
    560 -1;19681 -1;19569 -1;19690 -1;20961 -1;21004 -1;17162 -1;17387 -1;19183 -1;19711 -1;19192 \
    -1;19720 -1;20874 -1;21018 -1;20198 -1;20455 -1;21155 -1;21265 -1;21165 -1;21270 -1;21347 -1;2\
    1378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04277 P006.1998;16061 P006.1999;16100 P006.1942;17004 P006.1975;17259 P006.1944;17008 P006.200\
    0;17268 P006.1946;18911 P006.1977;19367 P006.1948;17302 P006.1991;17367 P006.1950;19560 P006.1\
    979;19681 P006.1952;19569 P006.1993;19690 P006.1954;20961 P006.1981;21004 P006.1956;17162 P006\
    .2001;17387 P006.1958;19183 P006.1983;19711 P006.1960;19192 P006.2002;19720 P006.1962;20874 P0\
    06.1985;21018 P006.1964;20198 P006.1995;20455 P006.1966;21155 P006.1987;21265 P006.1968;21165 \
    P006.1997;21270 P006.2010;21347 P006.1989;21378 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-32653) 33554432, degreeTerms% "04272 1;04276 -\
    1;16880 -1;16978 -1;17004 -1;17259 -1;18846 -1;18899 -1;18911 -1;19367 -1;19062 -1;19162 -1;19\
    560 -1;19681 -1;20830 -1;20865 -1;20961 -1;21004 -1;19083 -1;19590 -1;19183 -1;19711 -1;20844 \
    -1;20982 -1;20874 -1;21018 -1;21106 -1;21142 -1;21155 -1;21265 -1;21292 -1;21338 -1;21347 -1;2\
    1378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04276 P006.1998;16880 P006.1974;16978 P006.1943;17004 P006.1975;17259 P006.1944;18846 P006.197\
    6;18899 P006.1947;18911 P006.1977;19367 P006.1948;19062 P006.1978;19162 P006.1951;19560 P006.1\
    979;19681 P006.1952;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;19083 P006\
    .1982;19590 P006.1959;19183 P006.1983;19711 P006.1960;20844 P006.1984;20982 P006.1963;20874 P0\
    06.1985;21018 P006.1964;21106 P006.1986;21142 P006.1967;21155 P006.1987;21265 P006.1968;21292 \
    P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4747) 2097152, degreeTerms% "04272 1;0427\
    5 -1;16887 -1;16993 -1;17008 -1;17268 -1;18846 -1;18899 -1;18911 -1;19367 -1;19070 -1;1917\
    0 -1;19569 -1;19690 -1;20830 -1;20865 -1;20961 -1;21004 -1;19092 -1;19599 -1;19192 -1;1972\
    0 -1;20844 -1;20982 -1;20874 -1;21018 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;2133\
    8 -1;21347 -1;21378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04275 P006.1998;16887 P006.2003;16993 P006.1945;17008 P006.2000;17268 P006.1946;18846 P006.197\
    6;18899 P006.1947;18911 P006.1977;19367 P006.1948;19070 P006.1992;19170 P006.1953;19569 P006.1\
    993;19690 P006.1954;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;19092 P006\
    .2004;19599 P006.1961;19192 P006.2002;19720 P006.1962;20844 P006.1984;20982 P006.1963;20874 P0\
    06.1985;21018 P006.1964;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 \
    P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1196269) 67108864, degreeTerms% "04272 1;04\
    274 -1;17038 -1;17148 -1;17302 -1;17367 -1;19062 -1;19162 -1;19560 -1;19681 -1;19070 -1;19\
    170 -1;19569 -1;19690 -1;20830 -1;20865 -1;20961 -1;21004 -1;20127 -1;20187 -1;20198 -1;20\
    455 -1;21106 -1;21142 -1;21155 -1;21265 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;21\
    338 -1;21347 -1;21378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04274 P006.1998;17038 P006.1990;17148 P006.1949;17302 P006.1991;17367 P006.1950;19062 P006.197\
    8;19162 P006.1951;19560 P006.1979;19681 P006.1952;19070 P006.1992;19170 P006.1953;19569 P006.1\
    993;19690 P006.1954;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;20127 P006\
    .1994;20187 P006.1965;20198 P006.1995;20455 P006.1966;21106 P006.1986;21142 P006.1967;21155 P0\
    06.1987;21265 P006.1968;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 \
    P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1213) 4194304, degreeTerms% "04272 1;04273 -1;17\
    052 -1;17317 -1;17162 -1;17387 -1;19083 -1;19590 -1;19183 -1;19711 -1;19092 -1;19599 -1;19192 \
    -1;19720 -1;20844 -1;20982 -1;20874 -1;21018 -1;20127 -1;20187 -1;20198 -1;20455 -1;21106 -1;2\
    1142 -1;21155 -1;21265 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;21338 -1;21347 -1;2137\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04273 P006.1998;17052 P006.2005;17317 P006.1957;17162 P006.2001;17387 P006.1958;19083 P006.198\
    2;19590 P006.1959;19183 P006.1983;19711 P006.1960;19092 P006.2004;19599 P006.1961;19192 P006.2\
    002;19720 P006.1962;20844 P006.1984;20982 P006.1963;20874 P006.1985;21018 P006.1964;20127 P006\
    .1994;20187 P006.1965;20198 P006.1995;20455 P006.1966;21106 P006.1986;21142 P006.1967;21155 P0\
    06.1987;21265 P006.1968;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 \
    P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-85257) 33554432, degreeTerms% "00627 1;0063\
    2 -1;01555 -1;01805 -1;02837 -2;03391 -2;03545 -1;03728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00632 P001.0478;01555 P002.0776;01805 P002.0769;02837 P002.0817;03391 P002.0771;02837 P002.082\
    0;03391 P002.0773;03545 P002.0835;03728 P002.0834"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-356481) 16777216, degreeTerms% "00627 1;00629 -\
    1;01692 -1;01805 -1;03053 -2;03391 -2;03630 -1;03728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00629 P001.0478;01692 P002.0768;01805 P002.0769;03053 P002.0770;03391 P002.0771;03053 P002.077\
    2;03391 P002.0773;03630 P002.0774;03728 P002.0834"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1179979) 67108864, degreeTerms% "00627 1;00628 \
    -1;02120 -1;02837 -1;03053 -1;03391 -1;03155 -1;03545 -1;03630 -1;03728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00628 P001.0604;02120 P002.0780;02837 P002.0817;03053 P002.0770;03391 P002.0771;03155 P002.078\
    1;03545 P002.0835;03630 P002.0774;03728 P002.0834"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1179979) 67108864, degreeTerms% "00627 1;00628 \
    -1;02120 -1;02837 -1;03053 -1;03391 -1;03155 -1;03545 -1;03630 -1;03728 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-152789) 33554432, degreeTerms% "01685 1;01688 -\
    1;04284 -1;04446 -1;06604 -2;06984 -2;09329 -1;09479 -1;07690 -1;08052 -1;10668 -2;10903 -2;11\
    604 -1;11759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01688 P002.0776;04284 P002.0818;04446 P002.0783;06604 P002.0799;06984 P002.0785;06604 P002.080\
    0;06984 P002.0787;09329 P002.0801;09479 P002.0789;07690 P002.0819;08052 P002.0791;10668 P002.0\
    803;10903 P002.0793;10668 P002.0804;10903 P002.0795;11604 P002.0805;11759 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4585) 16777216, degreeTerms% "01685 1;01692 -1;\
    04207 -1;04446 -1;05807 -2;06984 -2;08532 -1;09479 -1;07394 -1;08052 -1;10190 -2;10903 -2;1147\
    8 -1;11759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01692 P002.0776;04207 P002.0782;04446 P002.0783;05807 P002.0784;06984 P002.0785;05807 P002.078\
    6;06984 P002.0787;08532 P002.0788;09479 P002.0789;07394 P002.0790;08052 P002.0791;10190 P002.0\
    792;10903 P002.0793;10190 P002.0794;10903 P002.0795;11478 P002.0796;11759 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-189919) 67108864, degreeTerms% "01685 1;01687 -\
    1;05385 -1;06604 -1;05807 -1;06984 -1;08455 -1;09329 -1;08532 -1;09479 -1;09993 -1;10668 -1;10\
    190 -1;10903 -1;11253 -1;11604 -1;11478 -1;11759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01687 P002.0806;05385 P002.0807;05807 P002.0784;06604 P002.0799;06984 P002.0785;08455 P002.080\
    8;08532 P002.0788;09329 P002.0801;09479 P002.0789;09993 P002.0809;10190 P002.0792;10668 P002.0\
    803;10903 P002.0793;11253 P002.0810;11478 P002.0796;11604 P002.0805;11759 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-189919) 67108864, degreeTerms% "01685 1;01687 -\
    1;05385 -1;06604 -1;05807 -1;06984 -1;08455 -1;09329 -1;08532 -1;09479 -1;09993 -1;10668 -1;10\
    190 -1;10903 -1;11253 -1;11604 -1;11478 -1;11759 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1892877) 67108864, degreeTerms% "01685 1;01686 \
    -1;07200 -1;07690 -1;07394 -1;08052 -1;09993 -2;10668 -2;10190 -2;10903 -2;11253 -1;11604 -1;1\
    1478 -1;11759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01686 P002.0776;07200 P002.0811;07394 P002.0790;07690 P002.0819;08052 P002.0791;09993 P002.080\
    9;10190 P002.0792;10668 P002.0803;10903 P002.0793;09993 P002.0812;10190 P002.0794;10668 P002.0\
    804;10903 P002.0795;11253 P002.0810;11478 P002.0796;11604 P002.0805;11759 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1432509) 67108864, degreeTerms% "01548 1;0\
    1555 -1;04159 -1;04404 -1;05702 -2;06873 -2;08486 -1;09411 -1;07365 -1;07992 -1;10121 -2;1\
    0803 -2;11350 -1;11690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01555 P002.0776;04159 P002.0782;04404 P002.0783;05702 P002.0823;06873 P002.0785;05702 P002.082\
    4;06873 P002.0787;08486 P006.2007;09411 P006.2008;07365 P002.0790;07992 P002.0791;10121 P002.0\
    827;10803 P002.0828;10121 P002.0825;10803 P002.0826;11350 P002.0796;11690 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-539265) 33554432, degreeTerms% "01548 1;01551 \
    -1;04283 -1;04404 -1;06471 -2;06873 -2;09228 -1;09411 -1;07689 -1;07992 -1;10493 -2;10803 -2;1\
    1535 -1;11690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01551 P002.0776;04283 P002.0798;04404 P002.0783;06471 P002.0799;06873 P002.0785;06471 P002.080\
    0;06873 P002.0787;09228 P002.0801;09411 P006.2008;07689 P002.0802;07992 P002.0791;10493 P002.0\
    803;10803 P002.0828;10493 P002.0804;10803 P002.0826;11535 P002.0805;11690 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (145675) 33554432, degreeTerms% "01548 1;01550 -\
    1;05231 -1;05702 -1;06471 -1;06873 -1;08347 -1;08486 -1;09228 -1;09411 -1;09874 -1;10121 -1;10\
    493 -1;10803 -1;11125 -1;11350 -1;11535 -1;11690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01550 P002.0806;05231 P002.0807;05702 P002.0823;06471 P002.0799;06873 P002.0785;08347 P002.080\
    8;08486 P006.2007;09228 P002.0801;09411 P006.2008;09874 P002.0809;10121 P002.0827;10493 P002.0\
    803;10803 P002.0828;11125 P002.0810;11350 P002.0796;11535 P002.0805;11690 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (145675) 33554432, degreeTerms% "01548 1;01550 -\
    1;05231 -1;05702 -1;06471 -1;06873 -1;08347 -1;08486 -1;09228 -1;09411 -1;09874 -1;10121 -1;10\
    493 -1;10803 -1;11125 -1;11350 -1;11535 -1;11690 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1365607) 67108864, degreeTerms% "01548 1;0\
    1549 -1;07166 -1;07365 -1;07689 -1;07992 -1;09874 -2;10121 -2;10493 -2;10803 -2;11125 -1;1\
    1350 -1;11535 -1;11690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01549 P002.0776;07166 P002.0811;07365 P002.0790;07689 P002.0802;07992 P002.0791;09874 P002.080\
    9;10121 P002.0827;10493 P002.0803;10803 P002.0828;09874 P002.0812;10121 P002.0825;10493 P002.0\
    804;10803 P002.0826;11125 P002.0810;11350 P002.0796;11535 P002.0805;11690 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (75177) 67108864, degreeTerms% "04279 1;0428\
    4 -1;16052 -1;16101 -1;16980 -2;17261 -2;18900 -1;19368 -1;17149 -1;17368 -1;19163 -2;1968\
    2 -2;20866 -1;21005 -1;17318 -1;17388 -1;19592 -2;19713 -2;20983 -1;21019 -1;20188 -1;2045\
    6 -1;21143 -2;21266 -2;21339 -1;21379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04284 P006.1998;16052 P006.1941;16101 P006.1942;16980 P006.1943;17261 P006.1944;16980 P006.194\
    5;17261 P006.1946;18900 P006.1947;19368 P006.1948;17149 P006.1949;17368 P006.1950;19163 P006.1\
    951;19682 P006.1952;19163 P006.1953;19682 P006.1954;20866 P006.1955;21005 P006.1956;17318 P006\
    .1957;17388 P006.1958;19592 P006.1959;19713 P006.1960;19592 P006.1961;19713 P006.1962;20983 P0\
    06.1963;21019 P006.1964;20188 P006.1965;20456 P006.1966;21143 P006.2011;21266 P006.2012;21143 \
    P006.2009;21266 P006.2010;21339 P006.1971;21379 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-304129) 16777216, degreeTerms% "04279 1;04283 -\
    1;16062 -1;16101 -1;17005 -2;17261 -2;18912 -1;19368 -1;17303 -1;17368 -1;19561 -2;19682 -2;20\
    962 -1;21005 -1;17163 -1;17388 -1;19185 -2;19713 -2;20875 -1;21019 -1;20199 -1;20456 -1;21157 \
    -2;21266 -2;21348 -1;21379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04283 P006.1998;16062 P006.1999;16101 P006.1942;17005 P006.1975;17261 P006.1944;17005 P006.200\
    0;17261 P006.1946;18912 P006.1977;19368 P006.1948;17303 P006.1991;17368 P006.1950;19561 P006.1\
    979;19682 P006.1952;19561 P006.1993;19682 P006.1954;20962 P006.1981;21005 P006.1956;17163 P006\
    .2001;17388 P006.1958;19185 P006.1983;19713 P006.1960;19185 P006.2002;19713 P006.1962;20875 P0\
    06.1985;21019 P006.1964;20199 P006.1995;20456 P006.1966;21157 P006.1987;21266 P006.2012;21157 \
    P006.1997;21266 P006.2010;21348 P006.1989;21379 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-294947) 67108864, degreeTerms% "04279 1;04282 -\
    1;16881 -1;16980 -1;17005 -1;17261 -1;18847 -1;18900 -1;18912 -1;19368 -1;19063 -1;19163 -1;19\
    561 -1;19682 -1;20831 -1;20866 -1;20962 -1;21005 -1;19085 -1;19592 -1;19185 -1;19713 -1;20845 \
    -1;20983 -1;20875 -1;21019 -1;21108 -1;21143 -1;21157 -1;21266 -1;21293 -1;21339 -1;21348 -1;2\
    1379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04282 P006.2006;16881 P006.1974;16980 P006.1943;17005 P006.1975;17261 P006.1944;18847 P006.197\
    6;18900 P006.1947;18912 P006.1977;19368 P006.1948;19063 P006.1978;19163 P006.1951;19561 P006.1\
    979;19682 P006.1952;20831 P006.1980;20866 P006.1955;20962 P006.1981;21005 P006.1956;19085 P006\
    .1982;19592 P006.1959;19185 P006.1983;19713 P006.1960;20845 P006.1984;20983 P006.1963;20875 P0\
    06.1985;21019 P006.1964;21108 P006.1986;21143 P006.2011;21157 P006.1987;21266 P006.2012;21293 \
    P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-294947) 67108864, degreeTerms% "04279 1;04282 -\
    1;16881 -1;16980 -1;17005 -1;17261 -1;18847 -1;18900 -1;18912 -1;19368 -1;19063 -1;19163 -1;19\
    561 -1;19682 -1;20831 -1;20866 -1;20962 -1;21005 -1;19085 -1;19592 -1;19185 -1;19713 -1;20845 \
    -1;20983 -1;20875 -1;21019 -1;21108 -1;21143 -1;21157 -1;21266 -1;21293 -1;21339 -1;21348 -1;2\
    1379 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-89795) 8388608, degreeTerms% "04279 1;0428\
    1 -1;17039 -1;17149 -1;17303 -1;17368 -1;19063 -2;19163 -2;19561 -2;19682 -2;20831 -1;2086\
    6 -1;20962 -1;21005 -1;20128 -1;20188 -1;20199 -1;20456 -1;21108 -2;21143 -2;21157 -2;2126\
    6 -2;21293 -1;21339 -1;21348 -1;21379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04281 P006.1998;17039 P006.1990;17149 P006.1949;17303 P006.1991;17368 P006.1950;19063 P006.197\
    8;19163 P006.1951;19561 P006.1979;19682 P006.1952;19063 P006.1992;19163 P006.1953;19561 P006.1\
    993;19682 P006.1954;20831 P006.1980;20866 P006.1955;20962 P006.1981;21005 P006.1956;20128 P006\
    .1994;20188 P006.1965;20199 P006.1995;20456 P006.1966;21108 P006.1986;21143 P006.2011;21157 P0\
    06.1987;21266 P006.2012;21108 P006.1996;21143 P006.2009;21157 P006.1997;21266 P006.2010;21293 \
    P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (215155) 67108864, degreeTerms% "04279 1;0428\
    0 -1;17053 -1;17318 -1;17163 -1;17388 -1;19085 -2;19592 -2;19185 -2;19713 -2;20845 -1;2098\
    3 -1;20875 -1;21019 -1;20128 -1;20188 -1;20199 -1;20456 -1;21108 -2;21143 -2;21157 -2;2126\
    6 -2;21293 -1;21339 -1;21348 -1;21379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04280 P006.1998;17053 P006.2005;17318 P006.1957;17163 P006.2001;17388 P006.1958;19085 P006.198\
    2;19592 P006.1959;19185 P006.1983;19713 P006.1960;19085 P006.2004;19592 P006.1961;19185 P006.2\
    002;19713 P006.1962;20845 P006.1984;20983 P006.1963;20875 P006.1985;21019 P006.1964;20128 P006\
    .1994;20188 P006.1965;20199 P006.1995;20456 P006.1966;21108 P006.1986;21143 P006.2011;21157 P0\
    06.1987;21266 P006.2012;21108 P006.1996;21143 P006.2009;21157 P006.1997;21266 P006.2010;21293 \
    P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (70343) 67108864, degreeTerms% "01567 1;01576 -1;\
    04166 -1;04410 -1;05716 -1;06880 -1;05756 -1;06920 -1;08496 -1;09417 -1;07341 -1;07960 -1;1012\
    2 -1;10804 -1;10148 -1;10835 -1;11357 -1;11697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01576 P002.0776;04166 P002.0782;04410 P002.0783;05716 P002.0823;06880 P002.0785;05756 P002.082\
    4;06920 P002.0787;08496 P006.2007;09417 P006.2008;07341 P002.0790;07960 P002.0791;10122 P002.0\
    792;10804 P002.0793;10148 P002.0825;10835 P002.0826;11357 P002.0796;11697 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-300219) 67108864, degreeTerms% "01567 1;01571 -\
    1;04290 -1;04410 -1;06478 -1;06880 -1;06520 -1;06920 -1;09235 -1;09417 -1;07659 -1;07960 -1;10\
    486 -1;10804 -1;10542 -1;10835 -1;11542 -1;11697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01571 P002.0776;04290 P002.0798;04410 P002.0783;06478 P002.0799;06880 P002.0785;06520 P002.080\
    0;06920 P002.0787;09235 P002.0801;09417 P006.2008;07659 P002.0802;07960 P002.0791;10486 P002.0\
    803;10804 P002.0793;10542 P002.0804;10835 P002.0826;11542 P002.0805;11697 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (210533) 33554432, degreeTerms% "01567 1;0157\
    0 -1;05238 -1;05716 -1;06478 -1;06880 -1;08360 -1;08496 -1;09235 -1;09417 -1;09867 -1;1012\
    2 -1;10486 -1;10804 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01570 P002.0776;05238 P002.0807;05716 P002.0823;06478 P002.0799;06880 P002.0785;08360 P002.080\
    8;08496 P006.2007;09235 P002.0801;09417 P006.2008;09867 P002.0809;10122 P002.0792;10486 P002.0\
    803;10804 P002.0793;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1456501) 33554432, degreeTerms% "01567 1;01569 \
    -1;05315 -1;05756 -1;06520 -1;06920 -1;08360 -1;08496 -1;09235 -1;09417 -1;09916 -1;10148 -1;1\
    0542 -1;10835 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01569 P002.0776;05315 P002.0816;05756 P002.0824;06520 P002.0800;06920 P002.0787;08360 P002.080\
    8;08496 P006.2007;09235 P002.0801;09417 P006.2008;09916 P002.0812;10148 P002.0825;10542 P002.0\
    804;10835 P002.0826;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (50045) 33554432, degreeTerms% "01567 1;01568 -1;\
    07140 -1;07341 -1;07659 -1;07960 -1;09867 -1;10122 -1;10486 -1;10804 -1;09916 -1;10148 -1;1054\
    2 -1;10835 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01568 P002.0776;07140 P002.0811;07341 P002.0790;07659 P002.0802;07960 P002.0791;09867 P002.080\
    9;10122 P002.0792;10486 P002.0803;10804 P002.0793;09916 P002.0812;10148 P002.0825;10542 P002.0\
    804;10835 P002.0826;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (225363) 67108864, degreeTerms% "04285 1;04291 -\
    1;16053 -1;16102 -1;16981 -1;17262 -1;16994 -1;17269 -1;18901 -1;19369 -1;17150 -1;17369 -1;19\
    164 -1;19683 -1;19171 -1;19691 -1;20867 -1;21006 -1;17315 -1;17385 -1;19591 -1;19712 -1;19596 \
    -1;19717 -1;20984 -1;21020 -1;20182 -1;20450 -1;21143 -1;21266 -1;21148 -1;21271 -1;21340 -1;2\
    1380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04291 P006.1998;16053 P006.1941;16102 P006.1942;16981 P006.1943;17262 P006.1944;16994 P006.194\
    5;17269 P006.1946;18901 P006.1947;19369 P006.1948;17150 P006.1949;17369 P006.1950;19164 P006.1\
    951;19683 P006.1952;19171 P006.1953;19691 P006.1954;20867 P006.1955;21006 P006.1956;17315 P006\
    .1957;17385 P006.1958;19591 P006.1959;19712 P006.1960;19596 P006.1961;19717 P006.1962;20984 P0\
    06.1963;21020 P006.1964;20182 P006.1965;20450 P006.1966;21143 P006.1967;21266 P006.1968;21148 \
    P006.1969;21271 P006.1970;21340 P006.1971;21380 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1727589) 67108864, degreeTerms% "04285 1;0\
    4290 -1;16063 -1;16102 -1;17006 -1;17262 -1;17009 -1;17269 -1;18913 -1;19369 -1;17304 -1;1\
    7369 -1;19562 -1;19683 -1;19570 -1;19691 -1;20963 -1;21006 -1;17160 -1;17385 -1;19184 -1;1\
    9712 -1;19189 -1;19717 -1;20876 -1;21020 -1;20195 -1;20450 -1;21156 -1;21266 -1;21162 -1;2\
    1271 -1;21349 -1;21380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04290 P006.1998;16063 P006.1999;16102 P006.1942;17006 P006.1975;17262 P006.1944;17009 P006.200\
    0;17269 P006.1946;18913 P006.1977;19369 P006.1948;17304 P006.1991;17369 P006.1950;19562 P006.1\
    979;19683 P006.1952;19570 P006.1993;19691 P006.1954;20963 P006.1981;21006 P006.1956;17160 P006\
    .2001;17385 P006.1958;19184 P006.1983;19712 P006.1960;19189 P006.2002;19717 P006.1962;20876 P0\
    06.1985;21020 P006.1964;20195 P006.1995;20450 P006.1966;21156 P006.1987;21266 P006.1968;21162 \
    P006.1997;21271 P006.1970;21349 P006.1989;21380 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-208103) 16777216, degreeTerms% "04285 1;04\
    289 -1;16882 -1;16981 -1;17006 -1;17262 -1;18848 -1;18901 -1;18913 -1;19369 -1;19064 -1;19\
    164 -1;19562 -1;19683 -1;20832 -1;20867 -1;20963 -1;21006 -1;19084 -1;19591 -1;19184 -1;19\
    712 -1;20846 -1;20984 -1;20876 -1;21020 -1;21107 -1;21143 -1;21156 -1;21266 -1;21294 -1;21\
    340 -1;21349 -1;21380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04289 P006.1998;16882 P006.1974;16981 P006.1943;17006 P006.1975;17262 P006.1944;18848 P006.197\
    6;18901 P006.1947;18913 P006.1977;19369 P006.1948;19064 P006.1978;19164 P006.1951;19562 P006.1\
    979;19683 P006.1952;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;19084 P006\
    .1982;19591 P006.1959;19184 P006.1983;19712 P006.1960;20846 P006.1984;20984 P006.1963;20876 P0\
    06.1985;21020 P006.1964;21107 P006.1986;21143 P006.1967;21156 P006.1987;21266 P006.1968;21294 \
    P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2305113) 67108864, degreeTerms% "04285 1;0\
    4288 -1;16888 -1;16994 -1;17009 -1;17269 -1;18848 -1;18901 -1;18913 -1;19369 -1;19071 -1;1\
    9171 -1;19570 -1;19691 -1;20832 -1;20867 -1;20963 -1;21006 -1;19089 -1;19596 -1;19189 -1;1\
    9717 -1;20846 -1;20984 -1;20876 -1;21020 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;2\
    1340 -1;21349 -1;21380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04288 P006.1998;16888 P006.2003;16994 P006.1945;17009 P006.2000;17269 P006.1946;18848 P006.197\
    6;18901 P006.1947;18913 P006.1977;19369 P006.1948;19071 P006.1992;19171 P006.1953;19570 P006.1\
    993;19691 P006.1954;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;19089 P006\
    .2004;19596 P006.1961;19189 P006.2002;19717 P006.1962;20846 P006.1984;20984 P006.1963;20876 P0\
    06.1985;21020 P006.1964;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 \
    P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (569847) 16777216, degreeTerms% "04285 1;04287 -\
    1;17040 -1;17150 -1;17304 -1;17369 -1;19064 -1;19164 -1;19562 -1;19683 -1;19071 -1;19171 -1;19\
    570 -1;19691 -1;20832 -1;20867 -1;20963 -1;21006 -1;20122 -1;20182 -1;20195 -1;20450 -1;21107 \
    -1;21143 -1;21156 -1;21266 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;21340 -1;21349 -1;2\
    1380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04287 P006.1998;17040 P006.1990;17150 P006.1949;17304 P006.1991;17369 P006.1950;19064 P006.197\
    8;19164 P006.1951;19562 P006.1979;19683 P006.1952;19071 P006.1992;19171 P006.1953;19570 P006.1\
    993;19691 P006.1954;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;20122 P006\
    .1994;20182 P006.1965;20195 P006.1995;20450 P006.1966;21107 P006.1986;21143 P006.1967;21156 P0\
    06.1987;21266 P006.1968;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 \
    P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (869549) 67108864, degreeTerms% "04285 1;04286 -\
    1;17050 -1;17315 -1;17160 -1;17385 -1;19084 -1;19591 -1;19184 -1;19712 -1;19089 -1;19596 -1;19\
    189 -1;19717 -1;20846 -1;20984 -1;20876 -1;21020 -1;20122 -1;20182 -1;20195 -1;20450 -1;21107 \
    -1;21143 -1;21156 -1;21266 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;21340 -1;21349 -1;2\
    1380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04286 P006.1998;17050 P006.2005;17315 P006.1957;17160 P006.2001;17385 P006.1958;19084 P006.198\
    2;19591 P006.1959;19184 P006.1983;19712 P006.1960;19089 P006.2004;19596 P006.1961;19189 P006.2\
    002;19717 P006.1962;20846 P006.1984;20984 P006.1963;20876 P006.1985;21020 P006.1964;20122 P006\
    .1994;20182 P006.1965;20195 P006.1995;20450 P006.1966;21107 P006.1986;21143 P006.1967;21156 P0\
    06.1987;21266 P006.1968;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 \
    P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-535929) 33554432, degreeTerms% "00654 1;00657 -\
    1;01597 -1;01818 -1;02879 -1;03408 -1;03018 -1;03491 -1;03578 -1;03745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00657 P003.0998;01597 P002.0776;01818 P002.0769;02879 P002.0817;03408 P002.0771;03018 P002.082\
    0;03491 P002.0773;03578 P002.0813;03745 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-535929) 33554432, degreeTerms% "00654 1;00657 -\
    1;01597 -1;01818 -1;02879 -1;03408 -1;03018 -1;03491 -1;03578 -1;03745 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-7215941) 67108864, degreeTerms% "00654 1;00656 \
    -1;02059 -1;02879 -2;03408 -1;03116 -1;03578 -2;03745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00656 P001.0478;02059 P002.0780;02879 P002.0817;02879 P002.0821;03408 P002.0771;03116 P002.078\
    1;03578 P002.0813;03578 P002.0822;03745 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-28369) 524288, degreeTerms% "00654 1;00655 -1;0\
    2270 -1;03018 -2;03491 -1;03116 -1;03578 -2;03745 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00655 P001.0478;02270 P002.0814;03018 P002.0820;03018 P002.0829;03491 P002.0773;03116 P002.078\
    1;03578 P002.0813;03578 P002.0822;03745 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-492673) 16777216, degreeTerms% "01588 1;01592 -\
    1;04296 -1;04416 -1;06485 -1;06887 -1;06541 -1;06933 -1;09249 -1;09430 -1;07695 -1;08006 -1;10\
    507 -1;10816 -1;10605 -1;10869 -1;11567 -1;11722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01592 P002.0776;04296 P002.0798;04416 P002.0783;06485 P002.0799;06887 P002.0785;06541 P002.080\
    0;06933 P002.0787;09249 P002.0801;09430 P002.0789;07695 P002.0802;08006 P002.0791;10507 P002.0\
    803;10816 P002.0793;10605 P002.0804;10869 P002.0826;11567 P002.0805;11722 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1460523) 67108864, degreeTerms% "01588 1;01597 \
    -1;04172 -1;04416 -1;05723 -1;06887 -1;05777 -1;06933 -1;08503 -1;09430 -1;07371 -1;08006 -1;1\
    0129 -1;10816 -1;10175 -1;10869 -1;11385 -1;11722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01597 P002.0776;04172 P002.0782;04416 P002.0783;05723 P002.0823;06887 P002.0785;05777 P002.082\
    4;06933 P002.0787;08503 P002.0815;09430 P002.0789;07371 P002.0790;08006 P002.0791;10129 P002.0\
    792;10816 P002.0793;10175 P002.0825;10869 P002.0826;11385 P002.0796;11722 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-627463) 67108864, degreeTerms% "01588 1;01591 -\
    1;05245 -1;06485 -1;05723 -1;06887 -1;08367 -1;09249 -1;08503 -1;09430 -1;09881 -1;10507 -1;10\
    129 -1;10816 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01591 P002.0776;05245 P002.0807;05723 P002.0823;06485 P002.0799;06887 P002.0785;08367 P002.080\
    8;08503 P002.0815;09249 P002.0801;09430 P002.0789;09881 P002.0809;10129 P002.0792;10507 P002.0\
    803;10816 P002.0793;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-999215) 67108864, degreeTerms% "01588 1;01590 -\
    1;05336 -1;06541 -1;05777 -1;06933 -1;08367 -1;09249 -1;08503 -1;09430 -1;09965 -1;10605 -1;10\
    175 -1;10869 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01590 P002.0776;05336 P002.0816;05777 P002.0824;06541 P002.0800;06933 P002.0787;08367 P002.080\
    8;08503 P002.0815;09249 P002.0801;09430 P002.0789;09965 P002.0812;10175 P002.0825;10605 P002.0\
    804;10869 P002.0826;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-37757) 33554432, degreeTerms% "01588 1;0158\
    9 -1;07173 -1;07695 -1;07371 -1;08006 -1;09881 -1;10507 -1;10129 -1;10816 -1;09965 -1;1060\
    5 -1;10175 -1;10869 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01589 P002.0776;07173 P002.0811;07371 P002.0790;07695 P002.0802;08006 P002.0791;09881 P002.080\
    9;10129 P002.0792;10507 P002.0803;10816 P002.0793;09965 P002.0812;10175 P002.0825;10605 P002.0\
    804;10869 P002.0826;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (916335) 67108864, degreeTerms% "04292 1;0429\
    6 -1;16054 -1;16103 -1;16982 -1;17263 -1;16996 -1;17270 -1;18902 -1;19370 -1;17152 -1;1737\
    2 -2;19165 -1;19685 -2;19174 -1;19695 -2;20868 -1;21008 -2;17306 -1;19564 -1;19574 -1;2096\
    5 -1;20190 -1;20457 -1;21144 -1;21267 -1;21154 -1;21274 -1;21341 -1;21381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04296 P006.1940;16054 P006.1941;16103 P006.1942;16982 P006.1943;17263 P006.1944;16996 P006.194\
    5;17270 P006.1946;18902 P006.1947;19370 P006.1948;17152 P006.1949;17372 P006.1950;19165 P006.1\
    951;19685 P006.1952;19174 P006.1953;19695 P006.1954;20868 P006.1955;21008 P006.1956;17306 P006\
    .1957;17372 P006.1958;19564 P006.1959;19685 P006.1960;19574 P006.1961;19695 P006.1962;20965 P0\
    06.1963;21008 P006.1964;20190 P006.1965;20457 P006.1966;21144 P006.1967;21267 P006.1968;21154 \
    P006.2009;21274 P006.2010;21341 P006.1971;21381 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (916335) 67108864, degreeTerms% "04292 1;04296 -\
    1;16054 -1;16103 -1;16982 -1;17263 -1;16996 -1;17270 -1;18902 -1;19370 -1;17306 -1;17372 -2;19\
    564 -1;19685 -2;19574 -1;19695 -2;20965 -1;21008 -2;17152 -1;19165 -1;19174 -1;20868 -1;20190 \
    -1;20457 -1;21144 -1;21267 -1;21154 -1;21274 -1;21341 -1;21381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04296 P006.1940;16054 P006.1941;16103 P006.1942;16982 P006.1943;17263 P006.1944;16996 P006.194\
    5;17270 P006.1946;18902 P006.1947;19370 P006.1948;17152 P006.1949;17372 P006.1950;19165 P006.1\
    951;19685 P006.1952;19174 P006.1953;19695 P006.1954;20868 P006.1955;21008 P006.1956;17306 P006\
    .1957;17372 P006.1958;19564 P006.1959;19685 P006.1960;19574 P006.1961;19695 P006.1962;20965 P0\
    06.1963;21008 P006.1964;20190 P006.1965;20457 P006.1966;21144 P006.1967;21267 P006.1968;21154 \
    P006.2009;21274 P006.2010;21341 P006.1971;21381 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1715231) 67108864, degreeTerms% "04292 1;0\
    4295 -1;16883 -1;16982 -2;17263 -1;18849 -1;18902 -2;19370 -1;19065 -2;19165 -2;19564 -2;1\
    9685 -2;20833 -2;20868 -2;20965 -2;21008 -2;21109 -1;21144 -2;21267 -1;21295 -1;21341 -2;2\
    1381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04295 P006.1940;16883 P006.1974;16982 P006.1943;16982 P006.1975;17263 P006.1944;18849 P006.197\
    6;18902 P006.1947;18902 P006.1977;19370 P006.1948;19065 P006.1978;19165 P006.1951;19564 P006.1\
    979;19685 P006.1952;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;19065 P006\
    .1982;19564 P006.1959;19165 P006.1983;19685 P006.1960;20833 P006.1984;20965 P006.1963;20868 P0\
    06.1985;21008 P006.1964;21109 P006.1986;21144 P006.1967;21144 P006.1987;21267 P006.1968;21295 \
    P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1939953) 67108864, degreeTerms% "04292 1;0\
    4294 -1;16889 -1;16996 -2;17270 -1;18849 -1;18902 -2;19370 -1;19074 -2;19174 -2;19574 -2;1\
    9695 -2;20833 -2;20868 -2;20965 -2;21008 -2;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;2\
    1381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04294 P006.1940;16889 P006.2003;16996 P006.1945;16996 P006.2000;17270 P006.1946;18849 P006.197\
    6;18902 P006.1947;18902 P006.1977;19370 P006.1948;19074 P006.1992;19174 P006.1953;19574 P006.1\
    993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;19074 P006\
    .2004;19574 P006.1961;19174 P006.2002;19695 P006.1962;20833 P006.1984;20965 P006.1963;20868 P0\
    06.1985;21008 P006.1964;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 \
    P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (32255) 67108864, degreeTerms% "04292 1;0429\
    3 -1;17042 -1;17152 -1;17306 -1;17372 -1;19065 -1;19165 -1;19564 -1;19685 -1;19074 -1;1917\
    4 -1;19574 -1;19695 -1;20833 -1;20868 -1;20965 -1;21008 -1;20129 -1;20190 -2;20457 -1;2110\
    9 -1;21144 -2;21267 -1;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;21381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04293 P006.1940;17042 P006.1990;17152 P006.1949;17306 P006.1991;17372 P006.1950;19065 P006.197\
    8;19165 P006.1951;19564 P006.1979;19685 P006.1952;19074 P006.1992;19174 P006.1953;19574 P006.1\
    993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;20129 P006\
    .1994;20190 P006.1965;20190 P006.1995;20457 P006.1966;21109 P006.1986;21144 P006.1967;21144 P0\
    06.1987;21267 P006.1968;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 \
    P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (32255) 67108864, degreeTerms% "04292 1;0429\
    3 -1;17042 -1;17306 -1;17152 -1;17372 -1;19065 -1;19564 -1;19165 -1;19685 -1;19074 -1;1957\
    4 -1;19174 -1;19695 -1;20833 -1;20965 -1;20868 -1;21008 -1;20129 -1;20190 -2;20457 -1;2110\
    9 -1;21144 -2;21267 -1;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;21381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04293 P006.1940;17042 P006.1990;17152 P006.1949;17306 P006.1991;17372 P006.1950;19065 P006.197\
    8;19165 P006.1951;19564 P006.1979;19685 P006.1952;19074 P006.1992;19174 P006.1953;19574 P006.1\
    993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;20129 P006\
    .1994;20190 P006.1965;20190 P006.1995;20457 P006.1966;21109 P006.1986;21144 P006.1967;21144 P0\
    06.1987;21267 P006.1968;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 \
    P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-521261) 67108864, degreeTerms% "00674 1;00676 \
    -1;01618 -1;01831 -1;02921 -1;03441 -2;02976 -1;03599 -1;03758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00676 P003.1004;01618 P002.0776;01831 P002.0769;02921 P002.0817;03441 P002.0771;02976 P002.082\
    0;03441 P002.0831;03599 P002.0813;03758 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02992
end
end

/- ENReplay.Batches.Degree.B0047 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-521261) 67108864, degreeTerms% "00674 1;00676 -\
    1;01618 -1;01831 -1;02976 -1;03441 -2;02921 -1;03599 -1;03758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00676 P003.1004;01618 P002.0776;01831 P002.0769;02921 P002.0817;03441 P002.0771;02976 P002.082\
    0;03441 P002.0831;03599 P002.0813;03758 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1092343) 33554432, degreeTerms% "00674 1;00675 \
    -1;02141 -1;02921 -1;02976 -1;03441 -1;03169 -1;03599 -2;03758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00675 P003.1004;02141 P002.0780;02921 P002.0817;02976 P002.0821;03441 P002.0771;03169 P002.078\
    1;03599 P002.0813;03599 P002.0832;03758 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1092343) 33554432, degreeTerms% "00674 1;00675 \
    -1;02141 -1;02976 -1;02921 -1;03441 -1;03169 -1;03599 -2;03758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00675 P003.1004;02141 P002.0780;02921 P002.0817;02976 P002.0821;03441 P002.0771;03169 P002.078\
    1;03599 P002.0813;03599 P002.0832;03758 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1226485) 67108864, degreeTerms% "01609 1;01613 \
    -1;04300 -1;04423 -1;06527 -1;06927 -1;06499 -1;06901 -1;09256 -1;09437 -1;07699 -1;08013 -1;1\
    0598 -1;10862 -1;10514 -1;10823 -1;11574 -1;11729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01613 P002.0776;04300 P002.0798;04423 P002.0783;06499 P002.0799;06901 P002.0785;06527 P002.080\
    0;06927 P002.0787;09256 P002.0801;09437 P002.0789;07699 P002.0802;08013 P002.0791;10514 P002.0\
    803;10823 P002.0793;10598 P002.0804;10862 P002.0826;11574 P002.0805;11729 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-466579) 33554432, degreeTerms% "01609 1;01618 -\
    1;04178 -1;04423 -1;05763 -1;06927 -1;05737 -1;06901 -1;08510 -1;09437 -1;07377 -1;08013 -1;10\
    168 -1;10862 -1;10136 -1;10823 -1;11392 -1;11729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01618 P002.0776;04178 P002.0782;04423 P002.0783;05737 P002.0823;06901 P002.0785;05763 P002.082\
    4;06927 P002.0787;08510 P002.0815;09437 P002.0789;07377 P002.0790;08013 P002.0791;10136 P002.0\
    792;10823 P002.0793;10168 P002.0825;10862 P002.0826;11392 P002.0796;11729 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1149557) 33554432, degreeTerms% "01609 1;01611 \
    -1;05322 -1;06527 -1;05763 -1;06927 -1;08381 -1;09256 -1;08510 -1;09437 -1;09958 -1;10598 -1;1\
    0168 -1;10862 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01611 P002.0776;05322 P002.0816;05763 P002.0824;06527 P002.0800;06927 P002.0787;08381 P002.080\
    8;08510 P002.0815;09256 P002.0801;09437 P002.0789;09958 P002.0812;10168 P002.0825;10598 P002.0\
    804;10862 P002.0826;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-204643) 16777216, degreeTerms% "01609 1;01612 -\
    1;05259 -1;06499 -1;05737 -1;06901 -1;08381 -1;09256 -1;08510 -1;09437 -1;09888 -1;10514 -1;10\
    136 -1;10823 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01612 P002.0776;05259 P002.0807;05737 P002.0823;06499 P002.0799;06901 P002.0785;08381 P002.080\
    8;08510 P002.0815;09256 P002.0801;09437 P002.0789;09888 P002.0809;10136 P002.0792;10514 P002.0\
    803;10823 P002.0793;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-832177) 33554432, degreeTerms% "01609 1;01610 -\
    1;07180 -1;07699 -1;07377 -1;08013 -1;09958 -1;10598 -1;10168 -1;10862 -1;09888 -1;10514 -1;10\
    136 -1;10823 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01610 P002.0776;07180 P002.0811;07377 P002.0790;07699 P002.0802;08013 P002.0791;09888 P002.080\
    9;10136 P002.0792;10514 P002.0803;10823 P002.0793;09958 P002.0812;10168 P002.0825;10598 P002.0\
    804;10862 P002.0826;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (328937) 33554432, degreeTerms% "04297 1;0430\
    0 -1;16055 -1;16104 -1;16983 -1;17265 -2;16995 -1;18903 -1;19371 -1;17153 -1;17373 -2;1916\
    7 -1;19687 -2;19172 -1;19693 -2;20869 -1;21009 -2;17307 -1;19572 -1;19566 -1;20966 -1;2019\
    1 -1;20458 -1;21146 -1;21269 -2;21152 -1;21342 -1;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04300 P006.1973;16055 P006.1941;16104 P006.1942;16983 P006.1943;17265 P006.1944;16995 P006.194\
    5;17265 P006.2014;18903 P006.1947;19371 P006.1948;17153 P006.1949;17373 P006.1950;19167 P006.1\
    951;19687 P006.1952;19172 P006.1953;19693 P006.1954;20869 P006.1955;21009 P006.1956;17307 P006\
    .2015;17373 P006.2016;19572 P006.1959;19693 P006.1960;19566 P006.1961;19687 P006.1962;20966 P0\
    06.2017;21009 P006.2018;20191 P006.1965;20458 P006.1966;21146 P006.1967;21269 P006.1968;21152 \
    P006.2009;21269 P006.2019;21342 P006.1971;21382 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (328937) 33554432, degreeTerms% "04297 1;0430\
    0 -1;16055 -1;16104 -1;16995 -1;17265 -2;16983 -1;18903 -1;19371 -1;17307 -1;17373 -2;1956\
    6 -1;19687 -2;19572 -1;19693 -2;20966 -1;21009 -2;17153 -1;19172 -1;19167 -1;20869 -1;2019\
    1 -1;20458 -1;21152 -1;21269 -2;21146 -1;21342 -1;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04300 P006.1973;16055 P006.1941;16104 P006.1942;16983 P006.1943;17265 P006.1944;16995 P006.194\
    5;17265 P006.2014;18903 P006.1947;19371 P006.1948;17153 P006.1949;17373 P006.1950;19167 P006.1\
    951;19687 P006.1952;19172 P006.1953;19693 P006.1954;20869 P006.1955;21009 P006.1956;17307 P006\
    .2015;17373 P006.2016;19572 P006.1959;19693 P006.1960;19566 P006.1961;19687 P006.1962;20966 P0\
    06.2017;21009 P006.2018;20191 P006.1965;20458 P006.1966;21146 P006.1967;21269 P006.1968;21152 \
    P006.2009;21269 P006.2019;21342 P006.1971;21382 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-20917) 4194304, degreeTerms% "04297 1;0429\
    9 -1;16884 -1;16983 -1;16995 -1;17265 -1;18850 -1;18903 -2;19371 -1;19067 -1;19167 -1;1956\
    6 -1;19687 -1;20834 -2;20869 -2;20966 -2;21009 -2;19072 -1;19572 -1;19172 -1;19693 -1;2111\
    1 -1;21146 -1;21152 -1;21269 -1;21296 -1;21342 -2;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04299 P006.1973;16884 P006.1974;16983 P006.1943;16995 P006.1975;17265 P006.1944;18850 P006.197\
    6;18903 P006.1947;18903 P006.2020;19371 P006.1948;19067 P006.1978;19167 P006.1951;19566 P006.1\
    979;19687 P006.1952;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;19072 P006\
    .1982;19572 P006.1959;19172 P006.1983;19693 P006.1960;20834 P006.2021;20966 P006.2017;20869 P0\
    06.2022;21009 P006.2018;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21296 \
    P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-20917) 4194304, degreeTerms% "04297 1;0429\
    9 -1;16884 -1;16995 -1;16983 -1;17265 -1;18850 -1;18903 -2;19371 -1;19072 -1;19172 -1;1957\
    2 -1;19693 -1;20834 -2;20869 -2;20966 -2;21009 -2;19067 -1;19566 -1;19167 -1;19687 -1;2111\
    1 -1;21152 -1;21146 -1;21269 -1;21296 -1;21342 -2;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04299 P006.1973;16884 P006.1974;16983 P006.1943;16995 P006.1975;17265 P006.1944;18850 P006.197\
    6;18903 P006.1947;18903 P006.2020;19371 P006.1948;19067 P006.1978;19167 P006.1951;19566 P006.1\
    979;19687 P006.1952;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;19072 P006\
    .1982;19572 P006.1959;19172 P006.1983;19693 P006.1960;20834 P006.2021;20966 P006.2017;20869 P0\
    06.2022;21009 P006.2018;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21296 \
    P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (22697) 33554432, degreeTerms% "04297 1;0429\
    8 -1;17043 -1;17153 -1;17307 -1;17373 -1;19067 -1;19167 -1;19566 -1;19687 -1;19072 -1;1917\
    2 -1;19572 -1;19693 -1;20834 -1;20869 -1;20966 -1;21009 -1;20130 -1;20191 -2;20458 -1;2111\
    1 -2;21146 -2;21152 -2;21269 -2;21296 -1;21342 -2;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04298 P006.1973;17043 P006.1990;17153 P006.1949;17307 P006.1991;17373 P006.1950;19067 P006.197\
    8;19167 P006.1951;19566 P006.1979;19687 P006.1952;19072 P006.1992;19172 P006.1953;19572 P006.1\
    993;19693 P006.1954;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;20130 P006\
    .1994;20191 P006.1965;20191 P006.2025;20458 P006.1966;21111 P006.1986;21146 P006.1967;21152 P0\
    06.2023;21269 P006.1968;21111 P006.2026;21152 P006.2009;21146 P006.1997;21269 P006.2019;21296 \
    P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (22697) 33554432, degreeTerms% "04297 1;0429\
    8 -1;17043 -1;17307 -1;17153 -1;17373 -1;19072 -1;19572 -1;19172 -1;19693 -1;19067 -1;1956\
    6 -1;19167 -1;19687 -1;20834 -1;20966 -1;20869 -1;21009 -1;20130 -1;20191 -2;20458 -1;2111\
    1 -2;21146 -2;21152 -2;21269 -2;21296 -1;21342 -2;21382 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04298 P006.1973;17043 P006.1990;17153 P006.1949;17307 P006.1991;17373 P006.1950;19067 P006.197\
    8;19167 P006.1951;19566 P006.1979;19687 P006.1952;19072 P006.1992;19172 P006.1953;19572 P006.1\
    993;19693 P006.1954;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;20130 P006\
    .1994;20191 P006.1965;20191 P006.2025;20458 P006.1966;21111 P006.1986;21146 P006.1967;21152 P0\
    06.2023;21269 P006.1968;21111 P006.2026;21152 P006.2009;21146 P006.1997;21269 P006.2019;21296 \
    P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-654367) 33554432, degreeTerms% "01646 1;01650 \
    -1;04307 -1;04434 -1;06562 -1;06952 -1;06576 -1;06958 -1;09289 -1;09454 -1;07670 -1;07973 -1;1\
    0556 -1;10849 -1;10563 -1;10856 -1;11592 -1;11747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01650 P002.0776;04307 P002.0818;04434 P002.0783;06562 P002.0799;06952 P002.0785;06576 P002.080\
    0;06958 P002.0787;09289 P002.0801;09454 P002.0789;07670 P002.0802;07973 P002.0791;10556 P002.0\
    803;10849 P002.0793;10563 P002.0804;10856 P002.0795;11592 P002.0805;11747 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (450571) 16777216, degreeTerms% "01646 1;01655 -\
    1;04196 -1;04434 -1;05788 -1;06952 -1;05795 -1;06958 -1;08521 -1;09454 -1;07348 -1;07973 -1;10\
    155 -1;10849 -1;10162 -1;10856 -1;11418 -1;11747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01655 P002.0776;04196 P002.0782;04434 P002.0783;05788 P002.0823;06952 P002.0785;05795 P002.078\
    6;06958 P002.0787;08521 P002.0815;09454 P002.0789;07348 P002.0790;07973 P002.0791;10155 P002.0\
    792;10849 P002.0793;10162 P002.0794;10856 P002.0795;11418 P002.0796;11747 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2157287) 67108864, degreeTerms% "01646 1;01649 \
    -1;05350 -1;06562 -1;05788 -1;06952 -1;08427 -1;09289 -1;08521 -1;09454 -1;09923 -1;10556 -1;1\
    0155 -1;10849 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01649 P002.0776;05350 P002.0807;05788 P002.0823;06562 P002.0799;06952 P002.0785;08427 P002.080\
    8;08521 P002.0815;09289 P002.0801;09454 P002.0789;09923 P002.0809;10155 P002.0792;10556 P002.0\
    803;10849 P002.0793;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1256343) 67108864, degreeTerms% "01646 1;01648 \
    -1;05364 -1;06576 -1;05795 -1;06958 -1;08427 -1;09289 -1;08521 -1;09454 -1;09930 -1;10563 -1;1\
    0162 -1;10856 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01648 P002.0776;05364 P002.0816;05795 P002.0786;06576 P002.0800;06958 P002.0787;08427 P002.080\
    8;08521 P002.0815;09289 P002.0801;09454 P002.0789;09930 P002.0812;10162 P002.0794;10563 P002.0\
    804;10856 P002.0795;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (48719) 16777216, degreeTerms% "01646 1;01647 -1;\
    07147 -1;07670 -1;07348 -1;07973 -1;09923 -1;10556 -1;10155 -1;10849 -1;09930 -1;10563 -1;1016\
    2 -1;10856 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01647 P002.0776;07147 P002.0811;07348 P002.0790;07670 P002.0802;07973 P002.0791;09923 P002.080\
    9;10155 P002.0792;10556 P002.0803;10849 P002.0793;09930 P002.0812;10162 P002.0794;10563 P002.0\
    804;10856 P002.0795;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1179413) 67108864, degreeTerms% "04301 1;04307 -\
    1;16056 -1;16105 -1;16984 -1;17266 -1;16997 -1;17271 -1;18904 -1;19372 -1;17151 -1;17371 -1;19\
    166 -1;19686 -1;19173 -1;19694 -1;20870 -1;21010 -1;17311 -1;17378 -1;19579 -1;19700 -1;19581 \
    -1;19702 -1;20973 -1;21013 -1;20189 -1;20452 -1;21145 -1;21268 -1;21153 -1;21273 -1;21343 -1;2\
    1383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04307 P006.1998;16056 P006.1941;16105 P006.1942;16984 P006.1943;17266 P006.1944;16997 P006.194\
    5;17271 P006.1946;18904 P006.1947;19372 P006.1948;17151 P006.1949;17371 P006.1950;19166 P006.1\
    951;19686 P006.1952;19173 P006.1953;19694 P006.1954;20870 P006.1955;21010 P006.1956;17311 P006\
    .1957;17378 P006.1958;19579 P006.1959;19700 P006.1960;19581 P006.1961;19702 P006.1962;20973 P0\
    06.1963;21013 P006.1964;20189 P006.1965;20452 P006.2027;21145 P006.1967;21268 P006.1968;21153 \
    P006.2009;21273 P006.2019;21343 P006.1971;21383 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (223157) 67108864, degreeTerms% "04301 1;0430\
    6 -1;16059 -1;16105 -1;17000 -1;17266 -1;17001 -1;17271 -1;18908 -1;19372 -1;17305 -1;1737\
    1 -1;19565 -1;19686 -1;19573 -1;19694 -1;20967 -1;21010 -1;17157 -1;17378 -1;19178 -1;1970\
    0 -1;19180 -1;19702 -1;20872 -1;21013 -1;20184 -1;20452 -1;21149 -1;21268 -1;21151 -1;2127\
    3 -1;21345 -1;21383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04306 P006.1998;16059 P006.1999;16105 P006.1942;17000 P006.1975;17266 P006.1944;17001 P006.200\
    0;17271 P006.1946;18908 P006.1977;19372 P006.1948;17305 P006.1991;17371 P006.1950;19565 P006.1\
    979;19686 P006.1952;19573 P006.1993;19694 P006.1954;20967 P006.1981;21010 P006.1956;17157 P006\
    .2001;17378 P006.1958;19178 P006.1983;19700 P006.1960;19180 P006.2002;19702 P006.1962;20872 P0\
    06.1985;21013 P006.1964;20184 P006.1995;20452 P006.2027;21149 P006.1987;21268 P006.1968;21151 \
    P006.1997;21273 P006.2019;21345 P006.1989;21383 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-9257) 1048576, degreeTerms% "04301 1;04305 \
    -1;16885 -1;16984 -1;17000 -1;17266 -1;18851 -1;18904 -1;18908 -1;19372 -1;19066 -1;19166 \
    -1;19565 -1;19686 -1;20835 -1;20870 -1;20967 -1;21010 -1;19078 -1;19579 -1;19178 -1;19700 \
    -1;20840 -1;20973 -1;20872 -1;21013 -1;21110 -1;21145 -1;21149 -1;21268 -1;21297 -1;21343 \
    -1;21345 -1;21383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04305 P006.1998;16885 P006.1974;16984 P006.1943;17000 P006.1975;17266 P006.1944;18851 P006.197\
    6;18904 P006.1947;18908 P006.1977;19372 P006.1948;19066 P006.1978;19166 P006.1951;19565 P006.1\
    979;19686 P006.1952;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;19078 P006\
    .1982;19579 P006.1959;19178 P006.1983;19700 P006.1960;20840 P006.1984;20973 P006.1963;20872 P0\
    06.1985;21013 P006.1964;21110 P006.1986;21145 P006.1967;21149 P006.1987;21268 P006.1968;21297 \
    P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-139899) 8388608, degreeTerms% "04301 1;0430\
    4 -1;16890 -1;16997 -1;17001 -1;17271 -1;18851 -1;18904 -1;18908 -1;19372 -1;19073 -1;1917\
    3 -1;19573 -1;19694 -1;20835 -1;20870 -1;20967 -1;21010 -1;19080 -1;19581 -1;19180 -1;1970\
    2 -1;20840 -1;20973 -1;20872 -1;21013 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;2134\
    3 -1;21345 -1;21383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04304 P006.1998;16890 P006.2003;16997 P006.1945;17001 P006.2000;17271 P006.1946;18851 P006.197\
    6;18904 P006.1947;18908 P006.1977;19372 P006.1948;19073 P006.1992;19173 P006.1953;19573 P006.1\
    993;19694 P006.1954;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;19080 P006\
    .2004;19581 P006.1961;19180 P006.2002;19702 P006.1962;20840 P006.1984;20973 P006.1963;20872 P0\
    06.1985;21013 P006.1964;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 \
    P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At3
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2309947) 67108864, degreeTerms% "04301 1;04303 -\
    1;17041 -1;17151 -1;17305 -1;17371 -1;19066 -1;19166 -1;19565 -1;19686 -1;19073 -1;19173 -1;19\
    573 -1;19694 -1;20835 -1;20870 -1;20967 -1;21010 -1;20124 -1;20189 -1;20184 -1;20452 -1;21110 \
    -1;21145 -1;21149 -1;21268 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;21343 -1;21345 -1;2\
    1383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04303 P006.1998;17041 P006.1990;17151 P006.1949;17305 P006.1991;17371 P006.1950;19066 P006.197\
    8;19166 P006.1951;19565 P006.1979;19686 P006.1952;19073 P006.1992;19173 P006.1953;19573 P006.1\
    993;19694 P006.1954;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;20124 P006\
    .2028;20189 P006.1965;20184 P006.1995;20452 P006.2027;21110 P006.1986;21145 P006.1967;21149 P0\
    06.1987;21268 P006.1968;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 \
    P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (933447) 33554432, degreeTerms% "04301 1;0430\
    2 -1;17047 -1;17311 -1;17157 -1;17378 -1;19078 -1;19579 -1;19178 -1;19700 -1;19080 -1;1958\
    1 -1;19180 -1;19702 -1;20840 -1;20973 -1;20872 -1;21013 -1;20124 -1;20189 -1;20184 -1;2045\
    2 -1;21110 -1;21145 -1;21149 -1;21268 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;2134\
    3 -1;21345 -1;21383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04302 P006.1998;17047 P006.2005;17311 P006.1957;17157 P006.2001;17378 P006.1958;19078 P006.198\
    2;19579 P006.1959;19178 P006.1983;19700 P006.1960;19080 P006.2004;19581 P006.1961;19180 P006.2\
    002;19702 P006.1962;20840 P006.1984;20973 P006.1963;20872 P006.1985;21013 P006.1964;20124 P006\
    .2028;20189 P006.1965;20184 P006.1995;20452 P006.2027;21110 P006.1986;21145 P006.1967;21149 P0\
    06.1987;21268 P006.1968;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 \
    P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (10121) 67108864, degreeTerms% "01627 1;01634 -1;\
    04184 -1;04428 -1;05783 -2;06945 -2;08516 -1;09442 -1;07329 -1;07953 -1;10143 -2;10830 -2;1139\
    8 -1;11735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01634 P002.0776;04184 P002.0782;04428 P002.0783;05783 P002.0823;06945 P002.0785;05783 P002.082\
    4;06945 P002.0787;08516 P006.2007;09442 P006.2008;07329 P002.0790;07953 P002.0791;10143 P002.0\
    792;10830 P002.0793;10143 P002.0794;10830 P002.0795;11398 P002.0796;11735 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2794307) 67108864, degreeTerms% "01627 1;0\
    1630 -1;04312 -1;04428 -1;06555 -2;06945 -2;09276 -1;09442 -1;07652 -1;07953 -1;10535 -2;1\
    0830 -2;11580 -1;11735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01630 P002.0776;04312 P002.0798;04428 P002.0783;06555 P002.0799;06945 P002.0785;06555 P002.080\
    0;06945 P002.0787;09276 P002.0801;09442 P006.2008;07652 P002.0802;07953 P002.0791;10535 P002.0\
    803;10830 P002.0793;10535 P002.0804;10830 P002.0795;11580 P002.0805;11735 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (4441) 4194304, degreeTerms% "01627 1;01629 -1;0\
    5343 -1;05783 -1;06555 -1;06945 -1;08421 -1;08516 -1;09276 -1;09442 -1;09909 -1;10143 -1;1053\
    5 -1;10830 -1;11173 -1;11398 -1;11580 -1;11735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01629 P002.0806;05343 P002.0807;05783 P002.0823;06555 P002.0799;06945 P002.0785;08421 P002.080\
    8;08516 P006.2007;09276 P002.0801;09442 P006.2008;09909 P002.0809;10143 P002.0792;10535 P002.0\
    803;10830 P002.0793;11173 P002.0810;11398 P002.0796;11580 P002.0805;11735 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (4441) 4194304, degreeTerms% "01627 1;01629 -1;0\
    5343 -1;05783 -1;06555 -1;06945 -1;08421 -1;08516 -1;09276 -1;09442 -1;09909 -1;10143 -1;1053\
    5 -1;10830 -1;11173 -1;11398 -1;11580 -1;11735 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-425159) 33554432, degreeTerms% "01627 1;01628 \
    -1;07133 -1;07329 -1;07652 -1;07953 -1;09909 -2;10143 -2;10535 -2;10830 -2;11173 -1;11398 -1;1\
    1580 -1;11735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01628 P002.0776;07133 P002.0811;07329 P002.0790;07652 P002.0802;07953 P002.0791;09909 P002.080\
    9;10143 P002.0792;10535 P002.0803;10830 P002.0793;09909 P002.0812;10143 P002.0794;10535 P002.0\
    804;10830 P002.0795;11173 P002.0810;11398 P002.0796;11580 P002.0805;11735 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-546763) 67108864, degreeTerms% "04308 1;04313 \
    -1;16057 -1;16106 -1;16999 -2;17273 -2;18907 -1;19375 -1;17155 -1;17375 -1;19177 -2;19698 -2;2\
    0871 -1;21011 -1;17313 -1;17384 -1;19595 -2;19716 -2;20988 -1;21024 -1;20181 -1;20449 -1;2114\
    7 -2;21270 -2;21344 -1;21384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04313 P006.1998;16057 P006.1941;16106 P006.1942;16999 P006.1943;17273 P006.1944;16999 P006.194\
    5;17273 P006.1946;18907 P006.1947;19375 P006.1948;17155 P006.1949;17375 P006.1950;19177 P006.1\
    951;19698 P006.1952;19177 P006.1953;19698 P006.1954;20871 P006.1955;21011 P006.1956;17313 P006\
    .1957;17384 P006.1958;19595 P006.1959;19716 P006.1960;19595 P006.1961;19716 P006.1962;20988 P0\
    06.1963;21024 P006.1964;20181 P006.1965;20449 P006.1966;21147 P006.1967;21270 P006.1968;21147 \
    P006.1969;21270 P006.1970;21344 P006.1971;21384 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-48791) 33554432, degreeTerms% "04308 1;04312 -\
    1;16064 -1;16106 -1;17011 -2;17273 -2;18916 -1;19375 -1;17309 -1;17375 -1;19577 -2;19698 -2;20\
    971 -1;21011 -1;17159 -1;17384 -1;19188 -2;19716 -2;20880 -1;21024 -1;20194 -1;20449 -1;21161 \
    -2;21270 -2;21350 -1;21384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04312 P006.1998;16064 P006.1999;16106 P006.1942;17011 P006.1975;17273 P006.1944;17011 P006.200\
    0;17273 P006.1946;18916 P006.1977;19375 P006.1948;17309 P006.1991;17375 P006.1950;19577 P006.1\
    979;19698 P006.1952;19577 P006.1993;19698 P006.1954;20971 P006.1981;21011 P006.1956;17159 P006\
    .2001;17384 P006.1958;19188 P006.1983;19716 P006.1960;19188 P006.2002;19716 P006.1962;20880 P0\
    06.1985;21024 P006.1964;20194 P006.1995;20449 P006.1966;21161 P006.1987;21270 P006.1968;21161 \
    P006.1997;21270 P006.1970;21350 P006.1989;21384 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask247At1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (132103) 16777216, degreeTerms% "04308 1;0431\
    1 -1;16892 -1;16999 -1;17011 -1;17273 -1;18854 -1;18907 -1;18916 -1;19375 -1;19077 -1;1917\
    7 -1;19577 -1;19698 -1;20839 -1;20871 -1;20971 -1;21011 -1;19088 -1;19595 -1;19188 -1;1971\
    6 -1;20850 -1;20988 -1;20880 -1;21024 -1;21115 -1;21147 -1;21161 -1;21270 -1;21298 -1;2134\
    4 -1;21350 -1;21384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04311 P006.2006;16892 P006.1974;16999 P006.1943;17011 P006.1975;17273 P006.1944;18854 P006.197\
    6;18907 P006.1947;18916 P006.1977;19375 P006.1948;19077 P006.1978;19177 P006.1951;19577 P006.1\
    979;19698 P006.1952;20839 P006.1980;20871 P006.1955;20971 P006.1981;21011 P006.1956;19088 P006\
    .1982;19595 P006.1959;19188 P006.1983;19716 P006.1960;20850 P006.1984;20988 P006.1963;20880 P0\
    06.1985;21024 P006.1964;21115 P006.1986;21147 P006.1967;21161 P006.1987;21270 P006.1968;21298 \
    P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (132103) 16777216, degreeTerms% "04308 1;0431\
    1 -1;16892 -1;16999 -1;17011 -1;17273 -1;18854 -1;18907 -1;18916 -1;19375 -1;19077 -1;1917\
    7 -1;19577 -1;19698 -1;20839 -1;20871 -1;20971 -1;21011 -1;19088 -1;19595 -1;19188 -1;1971\
    6 -1;20850 -1;20988 -1;20880 -1;21024 -1;21115 -1;21147 -1;21161 -1;21270 -1;21298 -1;2134\
    4 -1;21350 -1;21384 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-433809) 33554432, degreeTerms% "04308 1;04310 -\
    1;17045 -1;17155 -1;17309 -1;17375 -1;19077 -2;19177 -2;19577 -2;19698 -2;20839 -1;20871 -1;20\
    971 -1;21011 -1;20121 -1;20181 -1;20194 -1;20449 -1;21115 -2;21147 -2;21161 -2;21270 -2;21298 \
    -1;21344 -1;21350 -1;21384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04310 P006.1998;17045 P006.1990;17155 P006.1949;17309 P006.1991;17375 P006.1950;19077 P006.197\
    8;19177 P006.1951;19577 P006.1979;19698 P006.1952;19077 P006.1992;19177 P006.1953;19577 P006.1\
    993;19698 P006.1954;20839 P006.1980;20871 P006.1955;20971 P006.1981;21011 P006.1956;20121 P006\
    .1994;20181 P006.1965;20194 P006.1995;20449 P006.1966;21115 P006.1986;21147 P006.1967;21161 P0\
    06.1987;21270 P006.1968;21115 P006.1996;21147 P006.1969;21161 P006.1997;21270 P006.1970;21298 \
    P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-457391) 33554432, degreeTerms% "04308 1;04309 -\
    1;17049 -1;17313 -1;17159 -1;17384 -1;19088 -2;19595 -2;19188 -2;19716 -2;20850 -1;20988 -1;20\
    880 -1;21024 -1;20121 -1;20181 -1;20194 -1;20449 -1;21115 -2;21147 -2;21161 -2;21270 -2;21298 \
    -1;21344 -1;21350 -1;21384 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04309 P006.1998;17049 P006.2005;17313 P006.1957;17159 P006.2001;17384 P006.1958;19088 P006.198\
    2;19595 P006.1959;19188 P006.1983;19716 P006.1960;19088 P006.2004;19595 P006.1961;19188 P006.2\
    002;19716 P006.1962;20850 P006.1984;20988 P006.1963;20880 P006.1985;21024 P006.1964;20121 P006\
    .1994;20181 P006.1965;20194 P006.1995;20449 P006.1966;21115 P006.1986;21147 P006.1967;21161 P0\
    06.1987;21270 P006.1968;21115 P006.1996;21147 P006.1969;21161 P006.1997;21270 P006.1970;21298 \
    P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At5
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-894571) 67108864, degreeTerms% "04314 1;04317 -\
    1;16060 -1;16107 -1;17002 -2;17274 -2;18909 -1;19376 -1;17156 -1;17377 -2;19179 -2;19701 -4;20\
    873 -1;21014 -2;17310 -1;19580 -2;20974 -1;20183 -1;20451 -1;21150 -2;21272 -2;21346 -1;21385 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04317 P006.1940;16060 P006.1941;16107 P006.1942;17002 P006.1943;17274 P006.1944;17002 P006.194\
    5;17274 P006.1946;18909 P006.1947;19376 P006.1948;17156 P006.1949;17377 P006.1950;19179 P006.1\
    951;19701 P006.1952;19179 P006.1953;19701 P006.1954;20873 P006.1955;21014 P006.1956;17310 P006\
    .1957;17377 P006.1958;19580 P006.1959;19701 P006.1960;19580 P006.1961;19701 P006.1962;20974 P0\
    06.1963;21014 P006.1964;20183 P006.1965;20451 P006.1966;21150 P006.1967;21272 P006.1968;21150 \
    P006.1969;21272 P006.1970;21346 P006.1971;21385 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-894571) 67108864, degreeTerms% "04314 1;04317 -\
    1;16060 -1;16107 -1;17002 -2;17274 -2;18909 -1;19376 -1;17310 -1;17377 -2;19580 -2;19701 -4;20\
    974 -1;21014 -2;17156 -1;19179 -2;20873 -1;20183 -1;20451 -1;21150 -2;21272 -2;21346 -1;21385 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04317 P006.1940;16060 P006.1941;16107 P006.1942;17002 P006.1943;17274 P006.1944;17002 P006.194\
    5;17274 P006.1946;18909 P006.1947;19376 P006.1948;17156 P006.1949;17377 P006.1950;19179 P006.1\
    951;19701 P006.1952;19179 P006.1953;19701 P006.1954;20873 P006.1955;21014 P006.1956;17310 P006\
    .1957;17377 P006.1958;19580 P006.1959;19701 P006.1960;19580 P006.1961;19701 P006.1962;20974 P0\
    06.1963;21014 P006.1964;20183 P006.1965;20451 P006.1966;21150 P006.1967;21272 P006.1968;21150 \
    P006.1969;21272 P006.1970;21346 P006.1971;21385 P006.1972"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At0
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2238035) 33554432, degreeTerms% "04314 1;04316 \
    -1;16893 -1;17002 -2;17274 -1;18855 -1;18909 -2;19376 -1;19079 -2;19179 -2;19580 -2;19701 -2;2\
    0841 -2;20873 -2;20974 -2;21014 -2;21117 -1;21150 -2;21272 -1;21299 -1;21346 -2;21385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04316 P006.1973;16893 P006.1974;17002 P006.1943;17002 P006.1975;17274 P006.1944;18855 P006.197\
    6;18909 P006.1947;18909 P006.1977;19376 P006.1948;19079 P006.1978;19179 P006.1951;19580 P006.1\
    979;19701 P006.1952;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;19079 P006\
    .1982;19580 P006.1959;19179 P006.1983;19701 P006.1960;20841 P006.1984;20974 P006.1963;20873 P0\
    06.1985;21014 P006.1964;21117 P006.1986;21150 P006.1967;21150 P006.1987;21272 P006.1968;21299 \
    P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At2
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2238035) 33554432, degreeTerms% "04314 1;04316 \
    -1;16893 -1;17002 -2;17274 -1;18855 -1;18909 -2;19376 -1;19079 -2;19179 -2;19580 -2;19701 -2;2\
    0841 -2;20873 -2;20974 -2;21014 -2;21117 -1;21150 -2;21272 -1;21299 -1;21346 -2;21385 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (545953) 33554432, degreeTerms% "04314 1;0431\
    5 -1;17046 -1;17156 -1;17310 -1;17377 -1;19079 -2;19179 -2;19580 -2;19701 -2;20841 -1;2087\
    3 -1;20974 -1;21014 -1;20123 -1;20183 -2;20451 -1;21117 -2;21150 -4;21272 -2;21299 -1;2134\
    6 -2;21385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04315 P006.1940;17046 P006.1990;17156 P006.1949;17310 P006.1991;17377 P006.1950;19079 P006.197\
    8;19179 P006.1951;19580 P006.1979;19701 P006.1952;19079 P006.1992;19179 P006.1953;19580 P006.1\
    993;19701 P006.1954;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;20123 P006\
    .1994;20183 P006.1965;20183 P006.1995;20451 P006.1966;21117 P006.1986;21150 P006.1967;21150 P0\
    06.1987;21272 P006.1968;21117 P006.1996;21150 P006.1969;21150 P006.1997;21272 P006.1970;21299 \
    P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (545953) 33554432, degreeTerms% "04314 1;0431\
    5 -1;17046 -1;17310 -1;17156 -1;17377 -1;19079 -2;19580 -2;19179 -2;19701 -2;20841 -1;2097\
    4 -1;20873 -1;21014 -1;20123 -1;20183 -2;20451 -1;21117 -2;21150 -4;21272 -2;21299 -1;2134\
    6 -2;21385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04315 P006.1940;17046 P006.1990;17156 P006.1949;17310 P006.1991;17377 P006.1950;19079 P006.197\
    8;19179 P006.1951;19580 P006.1979;19701 P006.1952;19079 P006.1992;19179 P006.1953;19580 P006.1\
    993;19701 P006.1954;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;20123 P006\
    .1994;20183 P006.1965;20183 P006.1995;20451 P006.1966;21117 P006.1986;21150 P006.1967;21150 P0\
    06.1987;21272 P006.1968;21117 P006.1996;21150 P006.1969;21150 P006.1997;21272 P006.1970;21299 \
    P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask247At4
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1615055) 33554432, degreeTerms% "01705 1;0\
    1709 -1;04323 -1;04452 -1;07716 -1;08072 -1;07787 -2;08112 -2;11121 -2;11531 -2;11175 -1;1\
    1582 -1;11792 -1;11886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01709 P002.0709;04323 P002.0836;04452 P002.0837;07716 P002.0838;08072 P002.0839;07787 P002.084\
    0;08112 P002.0841;11121 P002.0842;11531 P002.0843;07787 P002.0844;08112 P002.0845;11121 P002.0\
    846;11531 P002.0847;11175 P002.0848;11582 P002.0849;11792 P002.0850;11886 P002.0851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-671039) 33554432, degreeTerms% "01705 1;01708 \
    -1;04364 -1;04452 -1;07826 -1;08072 -1;07846 -2;08112 -2;11201 -2;11531 -2;11234 -1;11582 -1;1\
    1825 -1;11886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01708 P002.0709;04364 P002.0852;04452 P002.0837;07826 P002.0853;08072 P002.0839;07846 P002.085\
    4;08112 P002.0841;11201 P002.0855;11531 P002.0843;07846 P002.0856;08112 P002.0845;11201 P002.0\
    857;11531 P002.0847;11234 P002.0858;11582 P002.0849;11825 P002.0859;11886 P002.0851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (660893) 33554432, degreeTerms% "01705 1;01707 -\
    1;07412 -1;07716 -1;07826 -1;08072 -1;10932 -2;11121 -2;11201 -2;11531 -2;11763 -1;11792 -1;11\
    825 -1;11886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01707 P002.0709;07412 P002.0860;07716 P002.0838;07826 P002.0853;08072 P002.0839;10932 P002.087\
    0;11121 P002.0842;11201 P002.0855;11531 P002.0843;10932 P002.0871;11121 P002.0846;11201 P002.0\
    857;11531 P002.0847;11763 P002.0863;11792 P002.0850;11825 P002.0859;11886 P002.0851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2963293) 67108864, degreeTerms% "01705 1;0\
    1706 -1;07444 -1;07787 -1;07846 -1;08112 -1;10932 -1;11121 -1;11201 -1;11531 -1;10961 -1;1\
    1175 -1;11234 -1;11582 -1;11763 -1;11792 -1;11825 -1;11886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01706 P002.0763;07444 P002.0864;07787 P002.0840;07846 P002.0854;08112 P002.0841;10932 P002.087\
    0;11121 P002.0842;11201 P002.0855;11531 P002.0843;10961 P002.0865;11175 P002.0848;11234 P002.0\
    858;11582 P002.0849;11763 P002.0863;11792 P002.0850;11825 P002.0859;11886 P002.0851"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2963293) 67108864, degreeTerms% "01705 1;0\
    1706 -1;07444 -1;07787 -1;07846 -1;08112 -1;10932 -1;11121 -1;11201 -1;11531 -1;10961 -1;1\
    1175 -1;11234 -1;11582 -1;11763 -1;11792 -1;11825 -1;11886 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (845521) 67108864, degreeTerms% "04318 1;04323 -\
    1;16065 -1;16108 -1;17166 -1;17391 -1;17179 -2;17399 -2;19266 -2;19810 -2;19275 -1;19820 -1;20\
    898 -1;21047 -1;17488 -1;17579 -1;20283 -1;20559 -1;20296 -2;20574 -2;21195 -2;21309 -2;21205 \
    -1;21320 -1;21403 -1;21468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04323 P002.0836;16065 P006.2029;16108 P006.2030;17166 P006.2031;17391 P006.2032;17179 P006.203\
    3;17399 P006.2034;19266 P006.2035;19810 P006.2036;17179 P006.2037;17399 P006.2038;19266 P006.2\
    039;19810 P006.2040;19275 P006.2041;19820 P006.2042;20898 P006.2043;21047 P006.2044;17488 P006\
    .2045;17579 P006.2046;20283 P006.2047;20559 P006.2048;20296 P006.2049;20574 P006.2050;21195 P0\
    06.2051;21309 P006.2052;20296 P006.2053;20574 P006.2054;21195 P006.2055;21309 P006.2056;21205 \
    P006.2057;21320 P006.2058;21403 P006.2059;21468 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1215949472044179416123901766741573135)
    48576533260022579878717058408018608128, degreeTerms%
    "04318 1;04322 -1;16089 -1;16108 -1;17321 -1;17391 -1;17328 -2;17399 -2;19726 -2;19810 -2;\
      19736 -1;19820 -1;21026 -1;21047 -1;17547 -1;17579 -1;20463 -1;20559 -1;20478 -2;20574 -\
      2;21275 -2;21309 -2;21282 -1;21320 -1;21434 -1;21468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04322 P002.0836;16089 P006.2061;16108 P006.2030;17321 P006.2062;17391 P006.2032;17328 P006.206\
    3;17399 P006.2034;19726 P006.2064;19810 P006.2036;17328 P006.2065;17399 P006.2038;19726 P006.2\
    066;19810 P006.2040;19736 P006.2067;19820 P006.2042;21026 P006.2068;21047 P006.2044;17547 P006\
    .2069;17579 P006.2046;20463 P006.2070;20559 P006.2048;20478 P006.2071;20574 P006.2050;21275 P0\
    06.2072;21309 P006.2052;20478 P006.2073;20574 P006.2054;21275 P006.2074;21309 P006.2056;21282 \
    P006.2075;21320 P006.2058;21434 P006.2076;21468 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1220151447028433370000229430114839681)
    16192177753340859959572352802672869376, degreeTerms%
    "04318 1;04321 -1;17056 -1;17166 -1;17321 -1;17391 -1;19198 -2;19266 -2;19726 -2;19810 -2;\
      20882 -1;20898 -1;21026 -1;21047 -1;20205 -1;20283 -1;20463 -1;20559 -1;21167 -2;21195 -\
      2;21275 -2;21309 -2;21386 -1;21403 -1;21434 -1;21468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04321 P002.0836;17056 P006.2077;17166 P006.2031;17321 P006.2062;17391 P006.2032;19198 P006.207\
    8;19266 P006.2035;19726 P006.2064;19810 P006.2036;19198 P006.2079;19266 P006.2039;19726 P006.2\
    066;19810 P006.2040;20882 P006.2080;20898 P006.2043;21026 P006.2068;21047 P006.2044;20205 P006\
    .2081;20283 P006.2047;20463 P006.2070;20559 P006.2048;21167 P006.2082;21195 P006.2051;21275 P0\
    06.2072;21309 P006.2052;21167 P006.2083;21195 P006.2055;21275 P006.2074;21309 P006.2056;21386 \
    P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1878151) 67108864, degreeTerms% "04318 1;04\
    320 -1;17062 -1;17179 -1;17328 -1;17399 -1;19198 -1;19266 -1;19726 -1;19810 -1;19207 -1;19\
    275 -1;19736 -1;19820 -1;20882 -1;20898 -1;21026 -1;21047 -1;20218 -1;20296 -1;20478 -1;20\
    574 -1;21167 -1;21195 -1;21275 -1;21309 -1;21173 -1;21205 -1;21282 -1;21320 -1;21386 -1;21\
    403 -1;21434 -1;21468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04320 P006.2085;17062 P006.2086;17179 P006.2033;17328 P006.2063;17399 P006.2034;19198 P006.207\
    8;19266 P006.2035;19726 P006.2064;19810 P006.2036;19207 P006.2087;19275 P006.2041;19736 P006.2\
    067;19820 P006.2042;20882 P006.2080;20898 P006.2043;21026 P006.2068;21047 P006.2044;20218 P006\
    .2088;20296 P006.2049;20478 P006.2071;20574 P006.2050;21167 P006.2082;21195 P006.2051;21275 P0\
    06.2072;21309 P006.2052;21173 P006.2089;21205 P006.2057;21282 P006.2075;21320 P006.2058;21386 \
    P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1878151) 67108864, degreeTerms% "04318 1;04\
    320 -1;17062 -1;17179 -1;17328 -1;17399 -1;19198 -1;19266 -1;19726 -1;19810 -1;19207 -1;19\
    275 -1;19736 -1;19820 -1;20882 -1;20898 -1;21026 -1;21047 -1;20218 -1;20296 -1;20478 -1;20\
    574 -1;21167 -1;21195 -1;21275 -1;21309 -1;21173 -1;21205 -1;21282 -1;21320 -1;21386 -1;21\
    403 -1;21434 -1;21468 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-483670517131574877056673932338378855)
    12144133315005644969679264602004652032, degreeTerms%
    "04318 1;04319 -1;17456 -1;17488 -1;17547 -1;17579 -1;20205 -1;20283 -1;20463 -1;20559 -1;\
      20218 -2;20296 -2;20478 -2;20574 -2;21167 -2;21195 -2;21275 -2;21309 -2;21173 -1;21205 -\
      1;21282 -1;21320 -1;21386 -1;21403 -1;21434 -1;21468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04319 P002.0836;17456 P006.2090;17488 P006.2045;17547 P006.2069;17579 P006.2046;20205 P006.208\
    1;20283 P006.2047;20463 P006.2070;20559 P006.2048;20218 P006.2088;20296 P006.2049;20478 P006.2\
    071;20574 P006.2050;21167 P006.2082;21195 P006.2051;21275 P006.2072;21309 P006.2052;20218 P006\
    .2091;20296 P006.2053;20478 P006.2073;20574 P006.2054;21167 P006.2083;21195 P006.2055;21275 P0\
    06.2074;21309 P006.2056;21173 P006.2089;21205 P006.2057;21282 P006.2075;21320 P006.2058;21386 \
    P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-417871) 16777216, degreeTerms% "01721 1;01725 -\
    1;04329 -1;04457 -1;07729 -2;08084 -2;11127 -1;11537 -1;07793 -1;08117 -1;11134 -2;11544 -2;11\
    798 -1;11892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01725 P002.0709;04329 P002.0836;04457 P002.0837;07729 P002.0838;08084 P002.0839;07729 P002.084\
    0;08084 P002.0841;11127 P002.0842;11537 P002.0843;07793 P002.0844;08117 P002.0845;11134 P002.0\
    846;11544 P002.0847;11134 P002.0848;11544 P002.0849;11798 P002.0850;11892 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5776827) 67108864, degreeTerms% "01721 1;01724 \
    -1;04370 -1;04457 -1;07833 -2;08084 -2;11207 -1;11537 -1;07852 -1;08117 -1;11214 -2;11544 -2;1\
    1830 -1;11892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01724 P002.0709;04370 P002.0852;04457 P002.0837;07833 P002.0853;08084 P002.0839;07833 P002.085\
    4;08084 P002.0841;11207 P002.0855;11537 P002.0843;07852 P002.0856;08117 P002.0845;11214 P002.0\
    857;11544 P002.0847;11214 P002.0858;11544 P002.0849;11830 P002.0859;11892 P002.0851"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1779585) 67108864, degreeTerms% "01721 1;01723 \
    -1;07419 -1;07729 -1;07833 -1;08084 -1;10938 -1;11127 -1;11207 -1;11537 -1;10945 -1;11134 -1;1\
    1214 -1;11544 -1;11768 -1;11798 -1;11830 -1;11892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01723 P002.0866;07419 P002.0860;07729 P002.0838;07833 P002.0853;08084 P002.0839;10938 P002.086\
    1;11127 P002.0842;11207 P002.0855;11537 P002.0843;10945 P002.0862;11134 P002.0846;11214 P002.0\
    857;11544 P002.0847;11768 P002.0867;11798 P002.0850;11830 P002.0859;11892 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1779585) 67108864, degreeTerms% "01721 1;01723 \
    -1;07419 -1;07729 -1;07833 -1;08084 -1;10938 -1;11127 -1;11207 -1;11537 -1;10945 -1;11134 -1;1\
    1214 -1;11544 -1;11768 -1;11798 -1;11830 -1;11892 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-711775) 8388608, degreeTerms% "01721 1;0172\
    2 -1;07450 -1;07793 -1;07852 -1;08117 -1;10945 -2;11134 -2;11214 -2;11544 -2;11768 -1;1179\
    8 -1;11830 -1;11892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01722 P002.0709;07450 P002.0868;07793 P002.0844;07852 P002.0856;08117 P002.0845;10945 P002.086\
    2;11134 P002.0846;11214 P002.0857;11544 P002.0847;10945 P002.0865;11134 P002.0848;11214 P002.0\
    858;11544 P002.0849;11768 P002.0867;11798 P002.0850;11830 P002.0859;11892 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (607125) 16777216, degreeTerms% "04324 1;04329 -\
    1;16066 -1;16109 -1;17168 -2;17393 -2;19267 -1;19811 -1;17180 -1;17400 -1;19268 -2;19812 -2;20\
    899 -1;21048 -1;17489 -1;17580 -1;20285 -2;20561 -2;21196 -1;21310 -1;20297 -1;20575 -1;21197 \
    -2;21311 -2;21404 -1;21469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04329 P002.0836;16066 P006.2029;16109 P006.2030;17168 P006.2031;17393 P006.2032;17168 P006.203\
    3;17393 P006.2034;19267 P006.2035;19811 P006.2036;17180 P006.2037;17400 P006.2038;19268 P006.2\
    039;19812 P006.2040;19268 P006.2041;19812 P006.2042;20899 P006.2043;21048 P006.2044;17489 P006\
    .2045;17580 P006.2046;20285 P006.2047;20561 P006.2048;20285 P006.2049;20561 P006.2050;21196 P0\
    06.2051;21310 P006.2052;20297 P006.2053;20575 P006.2054;21197 P006.2055;21311 P006.2056;21197 \
    P006.2057;21311 P006.2058;21404 P006.2059;21469 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-742492890898164951086163426069176935)
    6928187166872959493434445777785061376, degreeTerms%
    "04324 1;04328 -1;16090 -1;16109 -1;17322 -2;17393 -2;19727 -1;19811 -1;17329 -1;17400 -1;\
      19728 -2;19812 -2;21027 -1;21048 -1;17548 -1;17580 -1;20465 -2;20561 -2;21276 -1;21310 -\
      1;20479 -1;20575 -1;21277 -2;21311 -2;21435 -1;21469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04328 P002.0836;16090 P006.2061;16109 P006.2030;17322 P006.2062;17393 P006.2032;17322 P006.206\
    3;17393 P006.2034;19727 P006.2064;19811 P006.2036;17329 P006.2065;17400 P006.2038;19728 P006.2\
    066;19812 P006.2040;19728 P006.2067;19812 P006.2042;21027 P006.2068;21048 P006.2044;17548 P006\
    .2069;17580 P006.2046;20465 P006.2070;20561 P006.2048;20465 P006.2071;20561 P006.2050;21276 P0\
    06.2072;21310 P006.2052;20479 P006.2073;20575 P006.2054;21277 P006.2092;21311 P006.2056;21277 \
    P006.2075;21311 P006.2058;21435 P006.2076;21469 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1932533) 67108864, degreeTerms% "04324 1;0\
    4327 -1;17057 -1;17168 -1;17322 -1;17393 -1;19199 -1;19267 -1;19727 -1;19811 -1;19200 -1;1\
    9268 -1;19728 -1;19812 -1;20883 -1;20899 -1;21027 -1;21048 -1;20207 -1;20285 -1;20465 -1;2\
    0561 -1;21168 -1;21196 -1;21276 -1;21310 -1;21169 -1;21197 -1;21277 -1;21311 -1;21387 -1;2\
    1404 -1;21435 -1;21469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04327 P006.2093;17057 P006.2077;17168 P006.2031;17322 P006.2062;17393 P006.2032;19199 P006.207\
    8;19267 P006.2035;19727 P006.2064;19811 P006.2036;19200 P006.2079;19268 P006.2039;19728 P006.2\
    066;19812 P006.2040;20883 P006.2080;20899 P006.2043;21027 P006.2068;21048 P006.2044;20207 P006\
    .2081;20285 P006.2047;20465 P006.2070;20561 P006.2048;21168 P006.2082;21196 P006.2051;21276 P0\
    06.2072;21310 P006.2052;21169 P006.2094;21197 P006.2055;21277 P006.2092;21311 P006.2056;21387 \
    P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1932533) 67108864, degreeTerms% "04324 1;0\
    4327 -1;17057 -1;17168 -1;17322 -1;17393 -1;19199 -1;19267 -1;19727 -1;19811 -1;19200 -1;1\
    9268 -1;19728 -1;19812 -1;20883 -1;20899 -1;21027 -1;21048 -1;20207 -1;20285 -1;20465 -1;2\
    0561 -1;21168 -1;21196 -1;21276 -1;21310 -1;21169 -1;21197 -1;21277 -1;21311 -1;21387 -1;2\
    1404 -1;21435 -1;21469 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1037687) 8388608, degreeTerms% "04324 1;04326 \
    -1;17063 -1;17180 -1;17329 -1;17400 -1;19200 -2;19268 -2;19728 -2;19812 -2;20883 -1;20899 -1;2\
    1027 -1;21048 -1;20219 -1;20297 -1;20479 -1;20575 -1;21169 -2;21197 -2;21277 -2;21311 -2;2138\
    7 -1;21404 -1;21435 -1;21469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04326 P002.0836;17063 P006.2095;17180 P006.2037;17329 P006.2065;17400 P006.2038;19200 P006.207\
    9;19268 P006.2039;19728 P006.2066;19812 P006.2040;19200 P006.2087;19268 P006.2041;19728 P006.2\
    067;19812 P006.2042;20883 P006.2080;20899 P006.2043;21027 P006.2068;21048 P006.2044;20219 P006\
    .2091;20297 P006.2053;20479 P006.2073;20575 P006.2054;21169 P006.2094;21197 P006.2055;21277 P0\
    06.2092;21311 P006.2056;21169 P006.2089;21197 P006.2057;21277 P006.2075;21311 P006.2058;21387 \
    P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2198969) 67108864, degreeTerms% "04324 1;0\
    4325 -1;17457 -1;17489 -1;17548 -1;17580 -1;20207 -2;20285 -2;20465 -2;20561 -2;21168 -1;2\
    1196 -1;21276 -1;21310 -1;20219 -1;20297 -1;20479 -1;20575 -1;21169 -2;21197 -2;21277 -2;2\
    1311 -2;21387 -1;21404 -1;21435 -1;21469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04325 P002.0836;17457 P006.2090;17489 P006.2045;17548 P006.2069;17580 P006.2046;20207 P006.208\
    1;20285 P006.2047;20465 P006.2070;20561 P006.2048;20207 P006.2088;20285 P006.2049;20465 P006.2\
    071;20561 P006.2050;21168 P006.2082;21196 P006.2051;21276 P006.2072;21310 P006.2052;20219 P006\
    .2091;20297 P006.2053;20479 P006.2073;20575 P006.2054;21169 P006.2094;21197 P006.2055;21277 P0\
    06.2092;21311 P006.2056;21169 P006.2089;21197 P006.2057;21277 P006.2075;21311 P006.2058;21387 \
    P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03056
end
end
