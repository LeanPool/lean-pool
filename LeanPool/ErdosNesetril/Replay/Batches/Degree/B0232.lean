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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows14400
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P049

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0232 -/
section
/- ENReplay.Batches.Degree.B0232 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-350603) 16777216, degreeTerms% "12566 1;12572 -\
    1;22198 -1;23678 -1;25380 -1;32672 -1;28296 -1;32693 -1;32702 -1;38743 -1;28552 -1;33361 -1;35\
    258 -1;39222 -1;38317 -1;39246 -1;43941 -1;44208 -1;32155 -1;43857 -1;35274 -1;43965 -1;38338 \
    -1;43970 -1;39252 -1;44227 -1;40954 -1;45122 -1;41546 -1;45241 -1;45169 -1;45252 -1;45259 -1;4\
    5292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12572 B14784.115;22198 B14784.67;23678 B14784.68;25380 B14784.69;32672 B14784.70;28296 B14784.\
    71;32693 B14784.72;32702 B14784.73;38743 B14784.74;28552 B14784.75;33361 B14784.76;35258 B1478\
    4.77;39222 B14784.78;38317 B14784.79;39246 B14784.80;43941 B14784.81;44208 B14784.82;32155 B14\
    784.83;43857 B14784.84;35274 B14784.85;43965 B14784.86;38338 B14784.87;43970 B14784.88;39252 B\
    14784.89;44227 B14784.90;40954 B14784.145;45122 B14784.92;41546 B14784.93;45241 B14784.94;4516\
    9 B14784.95;45252 B14784.96;45259 B14784.97;45292 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-235761) 8388608, degreeTerms% "12566 1;1257\
    1 -1;22216 -1;23678 -1;28310 -1;32672 -1;25390 -1;32693 -1;32707 -1;38743 -1;28585 -1;3336\
    1 -1;38332 -1;39222 -1;35291 -1;39246 -1;43954 -1;44208 -1;32189 -1;43857 -1;38350 -1;4396\
    5 -1;35288 -1;43970 -1;39266 -1;44227 -1;40990 -1;45122 -1;45162 -1;45241 -1;41586 -1;4525\
    2 -1;45261 -1;45292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12571 B14784.115;22216 B14784.130;23678 B14784.68;28310 B14784.100;32672 B14784.70;25390 B1478\
    4.131;32693 B14784.72;32707 B14784.102;38743 B14784.74;28585 B14784.117;33361 B14784.76;38332 \
    B14784.104;39222 B14784.78;35291 B14784.119;39246 B14784.80;43954 B14784.106;44208 B14784.82;3\
    2189 B14784.125;43857 B14784.84;38350 B14784.108;43965 B14784.86;35288 B14784.127;43970 B14784\
    .88;39266 B14784.110;44227 B14784.90;40990 B14784.121;45122 B14784.92;45162 B14784.112;45241 B\
    14784.94;41586 B14784.148;45252 B14784.96;45261 B14784.114;45292 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1672483) 67108864, degreeTerms% "12566 1;12\
    570 -1;22223 -1;25380 -1;28310 -1;32672 -1;23687 -1;32702 -1;32707 -1;38743 -1;32204 -1;35\
    258 -1;38332 -1;39222 -1;43848 -1;43941 -1;43954 -1;44208 -1;28567 -1;35274 -1;38350 -1;43\
    965 -1;33367 -1;39252 -1;39266 -1;44227 -1;40976 -1;41546 -1;45162 -1;45241 -1;45126 -1;45\
    259 -1;45261 -1;45292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12570 B14784.115;22223 B14784.99;25380 B14784.69;28310 B14784.100;32672 B14784.70;23687 B14784\
    .101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32204 B14784.103;35258 B14784.77;38332 B\
    14784.104;39222 B14784.78;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;28\
    567 B14784.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;33367 B14784.109;39252 B14784.\
    89;39266 B14784.110;44227 B14784.90;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B1\
    4784.94;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1030627) 67108864, degreeTerms% "12566 1;12\
    569 -1;22225 -1;28296 -1;25390 -1;32693 -1;23687 -1;32702 -1;32707 -1;38743 -1;32209 -1;38\
    317 -1;35291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;28573 -1;38338 -1;35288 -1;43\
    970 -1;33367 -1;39252 -1;39266 -1;44227 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45\
    259 -1;45261 -1;45292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12569 B14784.115;22225 B14784.135;28296 B14784.71;25390 B14784.131;32693 B14784.72;23687 B1478\
    4.101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32209 B14784.118;38317 B14784.79;35291 \
    B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;2\
    8573 B14784.126;38338 B14784.87;35288 B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784\
    .89;39266 B14784.110;44227 B14784.90;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B\
    14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-498129) 33554432, degreeTerms% "12566 1;12568 -\
    1;25861 -1;28552 -1;28585 -1;33361 -1;32204 -1;35258 -1;38332 -1;39222 -1;32209 -1;38317 -1;35\
    291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 \
    -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;4\
    5292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12568 B14784.115;25861 B14784.116;28552 B14784.75;28585 B14784.117;33361 B14784.76;32204 B1478\
    4.103;35258 B14784.77;38332 B14784.104;39222 B14784.78;32209 B14784.118;38317 B14784.79;35291 \
    B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;3\
    7205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B1478\
    4.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 \
    B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-387125) 16777216, degreeTerms% "12566 1;12567 -\
    1;25838 -1;32155 -1;32189 -1;43857 -1;28567 -1;35274 -1;38350 -1;43965 -1;28573 -1;38338 -1;35\
    288 -1;43970 -1;33367 -1;39252 -1;39266 -1;44227 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 \
    -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;4\
    5292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12567 B14784.115;25838 B14784.124;32155 B14784.83;32189 B14784.125;43857 B14784.84;28567 B1478\
    4.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;28573 B14784.126;38338 B14784.87;35288 \
    B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;3\
    7205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B1478\
    4.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 \
    B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 \
    -1;22201 -1;23680 -1;25384 -1;32675 -2;28301 -1;32704 -1;38744 -1;28558 -1;33362 -1;35264 -1;3\
    9225 -2;38319 -1;43943 -1;44209 -1;32159 -1;43859 -1;35277 -1;43967 -2;38341 -1;39256 -1;4422\
    8 -1;40960 -1;45123 -1;41557 -1;45243 -2;45164 -1;45260 -1;45293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.7\
    1;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784\
    .77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B147\
    84.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B1\
    4784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 \
    B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 \
    -1;22201 -1;23680 -1;28301 -1;32675 -2;25384 -1;32704 -1;38744 -1;28558 -1;33362 -1;38319 -1;3\
    9225 -2;35264 -1;43943 -1;44209 -1;32159 -1;43859 -1;38341 -1;43967 -2;35277 -1;39256 -1;4422\
    8 -1;40960 -1;45123 -1;45164 -1;45243 -2;41557 -1;45260 -1;45293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.7\
    1;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784\
    .77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B147\
    84.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B1\
    4784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 \
    B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 \
    -1;22224 -1;25384 -1;28301 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;35264 -1;38319 -1;3\
    9225 -1;43849 -1;43943 -2;44209 -1;28568 -1;35277 -1;38341 -1;43967 -1;33368 -1;39256 -2;4422\
    8 -1;40978 -1;41557 -1;45164 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.\
    101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B1\
    4784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;285\
    68 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.8\
    9;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14\
    784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 \
    -1;22224 -1;28301 -1;25384 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;38319 -1;35264 -1;3\
    9225 -1;43849 -1;43943 -2;44209 -1;28568 -1;38341 -1;35277 -1;43967 -1;33368 -1;39256 -2;4422\
    8 -1;40978 -1;45164 -1;41557 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.\
    101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B1\
    4784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;285\
    68 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.8\
    9;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14\
    784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6870125) 67108864, degreeTerms% "12573 1;1\
    2575 -1;25862 -1;28558 -2;33362 -1;32206 -2;35264 -2;38319 -2;39225 -2;43849 -1;43943 -2;4\
    4209 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;4\
    5293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12575 B14784.115;25862 B14784.116;28558 B14784.75;28558 B14784.117;33362 B14784.76;32206 B1478\
    4.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;32206 B14784.118;38319 B14784.79;35264 \
    B14784.119;39225 B14784.80;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;3\
    7206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784\
    .93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B\
    14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-56477) 2097152, degreeTerms% "12573 1;1257\
    4 -1;25839 -1;32159 -2;43859 -1;28568 -2;35277 -2;38341 -2;43967 -2;33368 -1;39256 -2;4422\
    8 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;4529\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12574 B14784.115;25839 B14784.124;32159 B14784.83;32159 B14784.125;43859 B14784.84;28568 B1478\
    4.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;28568 B14784.126;38341 B14784.87;35277 \
    B14784.127;43967 B14784.88;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;3\
    7206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784\
    .93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B\
    14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;1\
    2581 -1;22203 -1;23683 -1;25382 -1;32677 -2;28302 -1;32697 -1;38745 -1;28554 -1;33363 -1;3\
    5260 -2;39226 -2;38323 -1;39251 -1;43945 -2;44214 -2;32162 -1;43851 -1;38333 -1;43958 -1;4\
    0957 -1;45124 -1;41550 -1;45245 -2;45165 -1;45255 -1;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.\
    71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B1478\
    4.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14\
    784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B\
    14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;4516\
    5 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;1\
    2580 -1;22219 -1;23683 -1;28302 -1;32677 -1;25391 -1;32697 -2;38745 -1;28576 -1;33363 -1;3\
    8333 -1;39226 -1;35290 -2;39251 -2;43958 -2;44214 -2;32194 -1;43851 -1;38323 -1;43945 -1;4\
    0988 -1;45124 -1;45165 -1;45245 -1;41587 -1;45255 -2;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B1478\
    4.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 \
    B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;3\
    2194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784\
    .88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B\
    14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;1\
    2581 -1;22203 -1;25382 -1;28302 -1;32677 -2;23683 -1;32697 -1;38745 -1;32162 -1;35260 -2;3\
    8333 -1;39226 -2;43851 -1;43945 -2;43958 -1;44214 -2;28554 -1;38323 -1;33363 -1;39251 -1;4\
    0957 -1;41550 -1;45165 -1;45245 -2;45124 -1;45255 -1;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.\
    71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B1478\
    4.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14\
    784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B\
    14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;4516\
    5 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;1\
    2580 -1;22219 -1;28302 -1;25391 -1;32697 -2;23683 -1;32677 -1;38745 -1;32194 -1;38323 -1;3\
    5290 -2;39251 -2;43851 -1;43945 -1;43958 -2;44214 -2;28576 -1;38333 -1;33363 -1;39226 -1;4\
    0988 -1;45165 -1;41587 -1;45255 -2;45124 -1;45245 -1;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B1478\
    4.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 \
    B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;3\
    2194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784\
    .88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B\
    14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -\
    1;25843 -1;28554 -1;28576 -1;33363 -1;32162 -1;35260 -1;38333 -1;39226 -1;32194 -1;38323 -1;35\
    290 -1;39251 -1;43851 -1;43945 -1;43958 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 \
    -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B1478\
    4.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 \
    B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;3\
    7208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B1478\
    4.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;4525\
    5 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -\
    1;25843 -1;32162 -1;32194 -1;43851 -1;28554 -1;35260 -1;38323 -1;43945 -1;28576 -1;38333 -1;35\
    290 -1;43958 -1;33363 -1;39226 -1;39251 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 \
    -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B1478\
    4.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 \
    B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;3\
    7208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B1478\
    4.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;4525\
    5 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 \
    -1;22204 -1;23684 -1;25385 -1;32679 -1;28298 -1;32695 -2;38746 -1;28555 -1;33364 -1;35263 -1;3\
    9230 -1;38320 -2;39247 -2;43947 -2;44215 -2;32164 -1;43852 -1;35278 -1;43956 -1;40959 -1;4512\
    5 -1;41555 -1;45246 -1;45170 -1;45254 -2;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.\
    71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B1478\
    4.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14\
    784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 \
    B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;451\
    70 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -\
    1;22218 -1;23684 -1;28311 -1;32679 -2;25385 -1;32695 -1;38746 -1;28571 -1;33364 -1;38336 -2;39\
    230 -2;35278 -1;39247 -1;43956 -2;44215 -2;32192 -1;43852 -1;35263 -1;43947 -1;40979 -1;45125 \
    -1;45166 -1;45246 -2;41555 -1;45254 -1;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B1478\
    4.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 \
    B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;3\
    2192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B1478\
    4.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;4524\
    6 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -\
    1;22218 -1;25385 -1;28311 -1;32679 -2;23684 -1;32695 -1;38746 -1;32192 -1;35263 -1;38336 -2;39\
    230 -2;43852 -1;43947 -1;43956 -2;44215 -2;28571 -1;35278 -1;33364 -1;39247 -1;40979 -1;41555 \
    -1;45166 -1;45246 -2;45125 -1;45254 -1;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B1478\
    4.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 \
    B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;3\
    2192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B1478\
    4.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;4524\
    6 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 \
    -1;22204 -1;28298 -1;25385 -1;32695 -2;23684 -1;32679 -1;38746 -1;32164 -1;38320 -2;35278 -1;3\
    9247 -2;43852 -1;43947 -2;43956 -1;44215 -2;28555 -1;35263 -1;33364 -1;39230 -1;40959 -1;4517\
    0 -1;41555 -1;45254 -2;45125 -1;45246 -1;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.\
    71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B1478\
    4.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14\
    784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 \
    B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;451\
    70 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;1258\
    3 -1;25845 -1;28555 -1;28571 -1;33364 -1;32192 -1;35263 -1;38336 -1;39230 -1;32164 -1;3832\
    0 -1;35278 -1;39247 -1;43852 -1;43947 -1;43956 -1;44215 -1;37209 -1;40959 -2;40979 -2;4512\
    5 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B1478\
    4.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 \
    B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;3\
    7209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784\
    .93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B\
    14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;1258\
    3 -1;25845 -1;32164 -1;32192 -1;43852 -1;28571 -1;35278 -1;38336 -1;43956 -1;28555 -1;3832\
    0 -1;35263 -1;43947 -1;33364 -1;39247 -1;39230 -1;44215 -1;37209 -1;40959 -2;40979 -2;4512\
    5 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B1478\
    4.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 \
    B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;3\
    7209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784\
    .93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B\
    14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-782215) 67108864, degreeTerms% "12586 1;12592 -\
    1;22271 -1;23728 -1;25398 -1;32774 -1;28378 -1;33227 -1;32842 -1;38747 -1;28775 -1;33584 -1;35\
    301 -1;39345 -1;38532 -1;40411 -1;43972 -1;44229 -1;32295 -1;43908 -1;35334 -1;44020 -1;38869 \
    -1;44216 -1;39430 -1;44285 -1;41025 -1;45184 -1;41617 -1;45356 -1;45343 -1;45516 -1;45403 -1;4\
    5600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12592 B14784.155;22271 B14784.156;23728 B14784.157;25398 B14784.158;32774 B14784.159;28378 B14\
    784.160;33227 B14784.161;32842 B14784.162;38747 B14784.163;28775 B14784.164;33584 B14784.165;3\
    5301 B14784.166;39345 B14784.167;38532 B14784.168;40411 B14784.169;43972 B14784.170;44229 B147\
    84.171;32295 B14784.172;43908 B14784.173;35334 B14784.174;44020 B14784.175;38869 B14784.176;44\
    216 B14784.177;39430 B14784.178;44285 B14784.179;41025 B14784.180;45184 B14784.181;41617 B1478\
    4.182;45356 B14784.183;45343 B14784.184;45516 B14784.185;45403 B14784.186;45600 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-851979) 67108864, degreeTerms% "12586 1;12591 -\
    1;22754 -1;23728 -1;28412 -1;32774 -1;29003 -1;33227 -1;33295 -1;38747 -1;31407 -1;33584 -1;38\
    832 -1;39345 -1;39189 -1;40411 -1;44178 -1;44229 -1;38162 -1;43908 -1;38600 -1;44020 -1;39257 \
    -1;44216 -1;40460 -1;44285 -1;45128 -1;45184 -1;45296 -1;45356 -1;45431 -1;45516 -1;45555 -1;4\
    5600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12591 B14784.155;22754 B14784.188;23728 B14784.157;28412 B14784.189;32774 B14784.159;29003 B14\
    784.190;33227 B14784.161;33295 B14784.191;38747 B14784.163;31407 B14784.192;33584 B14784.165;3\
    8832 B14784.193;39345 B14784.167;39189 B14784.194;40411 B14784.169;44178 B14784.195;44229 B147\
    84.171;38162 B14784.196;43908 B14784.173;38600 B14784.197;44020 B14784.175;39257 B14784.198;44\
    216 B14784.177;40460 B14784.199;44285 B14784.179;45128 B14784.200;45184 B14784.181;45296 B1478\
    4.201;45356 B14784.183;45431 B14784.202;45516 B14784.185;45555 B14784.203;45600 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-229953) 16777216, degreeTerms% "12586 1;12\
    590 -1;22320 -1;25398 -1;28412 -1;32774 -1;23770 -1;32842 -1;33295 -1;38747 -1;32321 -1;35\
    301 -1;38832 -1;39345 -1;43863 -1;43972 -1;44178 -1;44229 -1;28840 -1;35334 -1;38600 -1;44\
    020 -1;33661 -1;39430 -1;40460 -1;44285 -1;41055 -1;41617 -1;45296 -1;45356 -1;45259 -1;45\
    403 -1;45555 -1;45600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12590 B14784.155;22320 B14784.204;25398 B14784.158;28412 B14784.189;32774 B14784.159;23770 B14\
    784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;32321 B14784.206;35301 B14784.166;3\
    8832 B14784.193;39345 B14784.167;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B147\
    84.171;28840 B14784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;33661 B14784.209;39\
    430 B14784.178;40460 B14784.199;44285 B14784.179;41055 B14784.210;41617 B14784.182;45296 B1478\
    4.201;45356 B14784.183;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-383107) 33554432, degreeTerms% "12586 1;12\
    589 -1;22803 -1;28378 -1;29003 -1;33227 -1;23770 -1;32842 -1;33295 -1;38747 -1;38146 -1;38\
    532 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;31472 -1;38869 -1;39257 -1;44\
    216 -1;33661 -1;39430 -1;40460 -1;44285 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45\
    403 -1;45555 -1;45600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12589 B14784.155;22803 B14784.212;28378 B14784.160;29003 B14784.190;33227 B14784.161;23770 B14\
    784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;38146 B14784.213;38532 B14784.168;3\
    9189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B147\
    84.171;31472 B14784.214;38869 B14784.176;39257 B14784.198;44216 B14784.177;33661 B14784.209;39\
    430 B14784.178;40460 B14784.199;44285 B14784.179;45169 B14784.215;45343 B14784.184;45431 B1478\
    4.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-12721) 1048576, degreeTerms% "12586 1;1258\
    8 -1;26745 -1;28775 -1;31407 -1;33584 -1;32321 -1;35301 -1;38832 -1;39345 -1;38146 -1;3853\
    2 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;38905 -1;41025 -1;45128 -1;4518\
    4 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;4540\
    3 -1;45555 -1;45600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12588 B14784.155;26745 B14784.216;28775 B14784.164;31407 B14784.192;33584 B14784.165;32321 B14\
    784.206;35301 B14784.166;38832 B14784.193;39345 B14784.167;38146 B14784.213;38532 B14784.168;3\
    9189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B147\
    84.171;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41\
    617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B1478\
    4.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-84125) 8388608, degreeTerms% "12586 1;1258\
    7 -1;26772 -1;32295 -1;38162 -1;43908 -1;28840 -1;35334 -1;38600 -1;44020 -1;31472 -1;3886\
    9 -1;39257 -1;44216 -1;33661 -1;39430 -1;40460 -1;44285 -1;38905 -1;41025 -1;45128 -1;4518\
    4 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;4540\
    3 -1;45555 -1;45600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12587 B14784.155;26772 B14784.218;32295 B14784.172;38162 B14784.196;43908 B14784.173;28840 B14\
    784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;31472 B14784.214;38869 B14784.176;3\
    9257 B14784.198;44216 B14784.177;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B147\
    84.179;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41\
    617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B1478\
    4.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-116275) 8388608, degreeTerms% "12593 1;12599 -\
    1;22272 -1;23729 -1;25393 -1;32775 -1;28379 -1;33229 -1;32793 -1;38748 -1;28776 -1;33585 -1;35\
    293 -1;39346 -1;38534 -1;40413 -1;43973 -1;44230 -1;32278 -1;43878 -1;35298 -1;43987 -1;38847 \
    -1;44193 -1;39367 -1;44247 -1;40995 -1;45185 -1;41591 -1;45357 -1;45318 -1;45517 -1;45378 -1;4\
    5601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12599 B14784.155;22272 B14784.156;23729 B14784.157;25393 B14784.158;32775 B14784.159;28379 B14\
    784.160;33229 B14784.161;32793 B14784.162;38748 B14784.163;28776 B14784.164;33585 B14784.165;3\
    5293 B14784.166;39346 B14784.167;38534 B14784.168;40413 B14784.169;43973 B14784.170;44230 B147\
    84.171;32278 B14784.172;43878 B14784.173;35298 B14784.174;43987 B14784.175;38847 B14784.219;44\
    193 B14784.220;39367 B14784.178;44247 B14784.179;40995 B14784.180;45185 B14784.181;41591 B1478\
    4.182;45357 B14784.183;45318 B14784.221;45517 B14784.185;45378 B14784.222;45601 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-742591) 67108864, degreeTerms% "12593 1;12\
    598 -1;22758 -1;23729 -1;28391 -1;32775 -1;29011 -1;33229 -1;33256 -1;38748 -1;31411 -1;33\
    585 -1;38833 -1;39346 -1;39194 -1;40413 -1;44179 -1;44230 -1;38166 -1;43878 -1;38561 -1;43\
    987 -1;39242 -1;44193 -1;40435 -1;44247 -1;45129 -1;45185 -1;45297 -1;45357 -1;45432 -1;45\
    517 -1;45530 -1;45601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12598 B14784.155;22758 B14784.188;23729 B14784.157;28391 B14784.189;32775 B14784.159;29011 B14\
    784.190;33229 B14784.161;33256 B14784.191;38748 B14784.163;31411 B14784.192;33585 B14784.165;3\
    8833 B14784.193;39346 B14784.167;39194 B14784.194;40413 B14784.169;44179 B14784.195;44230 B147\
    84.171;38166 B14784.223;43878 B14784.173;38561 B14784.197;43987 B14784.175;39242 B14784.198;44\
    193 B14784.220;40435 B14784.199;44247 B14784.179;45129 B14784.224;45185 B14784.181;45297 B1478\
    4.201;45357 B14784.183;45432 B14784.202;45517 B14784.185;45530 B14784.203;45601 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-300569) 33554432, degreeTerms% "12593 1;12597 -\
    1;22287 -1;25393 -1;28391 -1;32775 -1;23742 -1;32793 -1;33256 -1;38748 -1;32282 -1;35293 -1;38\
    833 -1;39346 -1;43864 -1;43973 -1;44179 -1;44230 -1;28795 -1;35298 -1;38561 -1;43987 -1;33606 \
    -1;39367 -1;40435 -1;44247 -1;40999 -1;41591 -1;45297 -1;45357 -1;45205 -1;45378 -1;45530 -1;4\
    5601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12597 B14784.155;22287 B14784.204;25393 B14784.158;28391 B14784.189;32775 B14784.159;23742 B14\
    784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;32282 B14784.206;35293 B14784.166;3\
    8833 B14784.193;39346 B14784.167;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B147\
    84.171;28795 B14784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;33606 B14784.209;39\
    367 B14784.178;40435 B14784.199;44247 B14784.179;40999 B14784.210;41591 B14784.182;45297 B1478\
    4.201;45357 B14784.183;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1157371) 67108864, degreeTerms% "12593 1;12\
    596 -1;22791 -1;28379 -1;29011 -1;33229 -1;23742 -1;32793 -1;33256 -1;38748 -1;38148 -1;38\
    534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;31451 -1;38847 -1;39242 -1;44\
    193 -1;33606 -1;39367 -1;40435 -1;44247 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45\
    378 -1;45530 -1;45601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12596 B14784.155;22791 B14784.212;28379 B14784.160;29011 B14784.190;33229 B14784.161;23742 B14\
    784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;38148 B14784.213;38534 B14784.168;3\
    9194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B147\
    84.171;31451 B14784.214;38847 B14784.219;39242 B14784.198;44193 B14784.220;33606 B14784.209;39\
    367 B14784.178;40435 B14784.199;44247 B14784.179;45136 B14784.215;45318 B14784.221;45432 B1478\
    4.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1615867) 67108864, degreeTerms% "12593 1;12\
    595 -1;26746 -1;28776 -1;31411 -1;33585 -1;32282 -1;35293 -1;38833 -1;39346 -1;38148 -1;38\
    534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;38903 -1;40995 -1;45129 -1;45\
    185 -1;40999 -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45\
    378 -1;45530 -1;45601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12595 B14784.155;26746 B14784.216;28776 B14784.164;31411 B14784.192;33585 B14784.165;32282 B14\
    784.206;35293 B14784.166;38833 B14784.193;39346 B14784.167;38148 B14784.213;38534 B14784.168;3\
    9194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B147\
    84.171;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41\
    591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B1478\
    4.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-722039) 67108864, degreeTerms% "12593 1;12594 -\
    1;26757 -1;32278 -1;38166 -1;43878 -1;28795 -1;35298 -1;38561 -1;43987 -1;31451 -1;38847 -1;39\
    242 -1;44193 -1;33606 -1;39367 -1;40435 -1;44247 -1;38903 -1;40995 -1;45129 -1;45185 -1;40999 \
    -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;4\
    5601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12594 B14784.155;26757 B14784.218;32278 B14784.172;38166 B14784.223;43878 B14784.173;28795 B14\
    784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;31451 B14784.214;38847 B14784.219;3\
    9242 B14784.198;44193 B14784.220;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B147\
    84.179;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41\
    591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B1478\
    4.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-404741) 67108864, degreeTerms% "12600 1;12606 -\
    1;22273 -1;23730 -1;25399 -1;32776 -1;28368 -1;33228 -1;32827 -1;38749 -1;28777 -1;33586 -1;35\
    303 -1;39348 -1;38533 -1;40412 -1;43974 -1;44231 -1;32287 -1;43899 -1;35331 -1;44011 -1;38846 \
    -1;44192 -1;39405 -1;44271 -1;41026 -1;45186 -1;41618 -1;45358 -1;45338 -1;45518 -1;45398 -1;4\
    5602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12606 B14784.155;22273 B14784.156;23730 B14784.157;25399 B14784.158;32776 B14784.159;28368 B14\
    784.160;33228 B14784.161;32827 B14784.162;38749 B14784.163;28777 B14784.164;33586 B14784.165;3\
    5303 B14784.166;39348 B14784.167;38533 B14784.168;40412 B14784.169;43974 B14784.170;44231 B147\
    84.171;32287 B14784.172;43899 B14784.173;35331 B14784.174;44011 B14784.175;38846 B14784.176;44\
    192 B14784.177;39405 B14784.178;44271 B14784.179;41026 B14784.180;45186 B14784.181;41618 B1478\
    4.182;45358 B14784.183;45338 B14784.184;45518 B14784.185;45398 B14784.186;45602 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-18785) 67108864, degreeTerms% "12600 1;1260\
    5 -1;22759 -1;23730 -1;28415 -1;32776 -1;29007 -1;33228 -1;33280 -1;38749 -1;31412 -1;3358\
    6 -1;38834 -1;39348 -1;39193 -1;40412 -1;44180 -1;44231 -1;38168 -1;43899 -1;38585 -1;4401\
    1 -1;39208 -1;44192 -1;40449 -1;44271 -1;45130 -1;45186 -1;45298 -1;45358 -1;45433 -1;4551\
    8 -1;45548 -1;45602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12605 B14784.155;22759 B14784.188;23730 B14784.157;28415 B14784.189;32776 B14784.159;29007 B14\
    784.190;33228 B14784.161;33280 B14784.191;38749 B14784.163;31412 B14784.192;33586 B14784.165;3\
    8834 B14784.193;39348 B14784.167;39193 B14784.194;40412 B14784.169;44180 B14784.195;44231 B147\
    84.171;38168 B14784.196;43899 B14784.173;38585 B14784.197;44011 B14784.175;39208 B14784.198;44\
    192 B14784.177;40449 B14784.199;44271 B14784.179;45130 B14784.200;45186 B14784.181;45298 B1478\
    4.201;45358 B14784.183;45433 B14784.202;45518 B14784.185;45548 B14784.203;45602 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-460879) 33554432, degreeTerms% "12600 1;12604 -\
    1;22313 -1;25399 -1;28415 -1;32776 -1;23762 -1;32827 -1;33280 -1;38749 -1;32323 -1;35303 -1;38\
    834 -1;39348 -1;43865 -1;43974 -1;44180 -1;44231 -1;28837 -1;35331 -1;38585 -1;44011 -1;33640 \
    -1;39405 -1;40449 -1;44271 -1;41050 -1;41618 -1;45298 -1;45358 -1;45250 -1;45398 -1;45548 -1;4\
    5602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12604 B14784.155;22313 B14784.204;25399 B14784.158;28415 B14784.189;32776 B14784.159;23762 B14\
    784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;32323 B14784.206;35303 B14784.166;3\
    8834 B14784.193;39348 B14784.167;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B147\
    84.171;28837 B14784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;33640 B14784.209;39\
    405 B14784.178;40449 B14784.199;44271 B14784.179;41050 B14784.210;41618 B14784.182;45298 B1478\
    4.201;45358 B14784.183;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-135573) 16777216, degreeTerms% "12600 1;12603 -\
    1;22770 -1;28368 -1;29007 -1;33228 -1;23762 -1;32827 -1;33280 -1;38749 -1;38147 -1;38533 -1;39\
    193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;31427 -1;38846 -1;39208 -1;44192 -1;33640 \
    -1;39405 -1;40449 -1;44271 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;4\
    5602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12603 B14784.155;22770 B14784.212;28368 B14784.160;29007 B14784.190;33228 B14784.161;23762 B14\
    784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;38147 B14784.213;38533 B14784.168;3\
    9193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B147\
    84.171;31427 B14784.214;38846 B14784.176;39208 B14784.198;44192 B14784.177;33640 B14784.209;39\
    405 B14784.178;40449 B14784.199;44271 B14784.179;45168 B14784.215;45338 B14784.184;45433 B1478\
    4.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-892703) 67108864, degreeTerms% "12600 1;12602 -\
    1;26747 -1;28777 -1;31412 -1;33586 -1;32323 -1;35303 -1;38834 -1;39348 -1;38147 -1;38533 -1;39\
    193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;38906 -1;41026 -1;45130 -1;45186 -1;41050 \
    -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;4\
    5602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12602 B14784.155;26747 B14784.216;28777 B14784.164;31412 B14784.192;33586 B14784.165;32323 B14\
    784.206;35303 B14784.166;38834 B14784.193;39348 B14784.167;38147 B14784.213;38533 B14784.168;3\
    9193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B147\
    84.171;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41\
    618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B1478\
    4.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1525365) 67108864, degreeTerms% "12600 1;12\
    601 -1;26769 -1;32287 -1;38168 -1;43899 -1;28837 -1;35331 -1;38585 -1;44011 -1;31427 -1;38\
    846 -1;39208 -1;44192 -1;33640 -1;39405 -1;40449 -1;44271 -1;38906 -1;41026 -1;45130 -1;45\
    186 -1;41050 -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45\
    398 -1;45548 -1;45602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12601 B14784.155;26769 B14784.218;32287 B14784.172;38168 B14784.196;43899 B14784.173;28837 B14\
    784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;31427 B14784.214;38846 B14784.176;3\
    9208 B14784.198;44192 B14784.177;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B147\
    84.179;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41\
    618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B1478\
    4.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-916053) 33554432, degreeTerms% "12607 1;12\
    613 -1;22274 -1;23731 -1;25400 -1;32778 -1;28380 -1;33231 -1;32843 -1;38751 -1;28778 -1;33\
    588 -1;35302 -1;39349 -1;38536 -1;40414 -1;43975 -1;44232 -1;32268 -1;43909 -1;35327 -1;44\
    022 -1;38867 -1;44218 -1;39423 -1;44286 -1;41006 -1;45187 -1;41597 -1;45359 -1;45344 -1;45\
    519 -1;45404 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12613 B14784.155;22274 B14784.156;23731 B14784.157;25400 B14784.158;32778 B14784.159;28380 B14\
    784.160;33231 B14784.161;32843 B14784.162;38751 B14784.163;28778 B14784.164;33588 B14784.165;3\
    5302 B14784.166;39349 B14784.167;38536 B14784.168;40414 B14784.169;43975 B14784.170;44232 B147\
    84.171;32268 B14784.172;43909 B14784.173;35327 B14784.174;44022 B14784.175;38867 B14784.176;44\
    218 B14784.177;39423 B14784.178;44286 B14784.179;41006 B14784.180;45187 B14784.181;41597 B1478\
    4.182;45359 B14784.183;45344 B14784.221;45519 B14784.185;45404 B14784.222;45603 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-728725) 33554432, degreeTerms% "12607 1;12\
    612 -1;22760 -1;23731 -1;28417 -1;32778 -1;29012 -1;33231 -1;33298 -1;38751 -1;31413 -1;33\
    588 -1;38835 -1;39349 -1;39195 -1;40414 -1;44181 -1;44232 -1;38164 -1;43909 -1;38602 -1;44\
    022 -1;39259 -1;44218 -1;40462 -1;44286 -1;45131 -1;45187 -1;45299 -1;45359 -1;45434 -1;45\
    519 -1;45556 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12612 B14784.155;22760 B14784.188;23731 B14784.157;28417 B14784.189;32778 B14784.159;29012 B14\
    784.190;33231 B14784.161;33298 B14784.191;38751 B14784.163;31413 B14784.192;33588 B14784.165;3\
    8835 B14784.193;39349 B14784.167;39195 B14784.194;40414 B14784.169;44181 B14784.195;44232 B147\
    84.171;38164 B14784.196;43909 B14784.173;38602 B14784.197;44022 B14784.175;39259 B14784.198;44\
    218 B14784.177;40462 B14784.199;44286 B14784.179;45131 B14784.200;45187 B14784.181;45299 B1478\
    4.201;45359 B14784.183;45434 B14784.202;45519 B14784.185;45556 B14784.203;45603 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-337371) 16777216, degreeTerms% "12607 1;12\
    611 -1;22321 -1;25400 -1;28417 -1;32778 -1;23771 -1;32843 -1;33298 -1;38751 -1;32322 -1;35\
    302 -1;38835 -1;39349 -1;43866 -1;43975 -1;44181 -1;44232 -1;28825 -1;35327 -1;38602 -1;44\
    022 -1;33655 -1;39423 -1;40462 -1;44286 -1;41044 -1;41597 -1;45299 -1;45359 -1;45257 -1;45\
    404 -1;45556 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12611 B14784.155;22321 B14784.204;25400 B14784.158;28417 B14784.189;32778 B14784.159;23771 B14\
    784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;32322 B14784.206;35302 B14784.166;3\
    8835 B14784.193;39349 B14784.167;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B147\
    84.171;28825 B14784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;33655 B14784.209;39\
    423 B14784.178;40462 B14784.199;44286 B14784.179;41044 B14784.210;41597 B14784.182;45299 B1478\
    4.201;45359 B14784.183;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-357097) 16777216, degreeTerms% "12607 1;12\
    610 -1;22804 -1;28380 -1;29012 -1;33231 -1;23771 -1;32843 -1;33298 -1;38751 -1;38149 -1;38\
    536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;31466 -1;38867 -1;39259 -1;44\
    218 -1;33655 -1;39423 -1;40462 -1;44286 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45\
    404 -1;45556 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12610 B14784.155;22804 B14784.212;28380 B14784.160;29012 B14784.190;33231 B14784.161;23771 B14\
    784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;38149 B14784.213;38536 B14784.168;3\
    9195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B147\
    84.171;31466 B14784.214;38867 B14784.176;39259 B14784.198;44218 B14784.177;33655 B14784.209;39\
    423 B14784.178;40462 B14784.199;44286 B14784.179;45154 B14784.215;45344 B14784.221;45434 B1478\
    4.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2543683) 33554432, degreeTerms% "12607 1;1\
    2609 -1;26748 -1;28778 -1;31413 -1;33588 -1;32322 -1;35302 -1;38835 -1;39349 -1;38149 -1;3\
    8536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;38885 -1;41006 -1;45131 -1;4\
    5187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;4\
    5404 -1;45556 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12609 B14784.155;26748 B14784.216;28778 B14784.164;31413 B14784.192;33588 B14784.165;32322 B14\
    784.206;35302 B14784.166;38835 B14784.193;39349 B14784.167;38149 B14784.213;38536 B14784.168;3\
    9195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B147\
    84.171;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41\
    597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B1478\
    4.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-791161) 33554432, degreeTerms% "12607 1;12\
    608 -1;26727 -1;32268 -1;38164 -1;43909 -1;28825 -1;35327 -1;38602 -1;44022 -1;31466 -1;38\
    867 -1;39259 -1;44218 -1;33655 -1;39423 -1;40462 -1;44286 -1;38885 -1;41006 -1;45131 -1;45\
    187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45\
    404 -1;45556 -1;45603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12608 B14784.155;26727 B14784.218;32268 B14784.172;38164 B14784.196;43909 B14784.173;28825 B14\
    784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;31466 B14784.214;38867 B14784.176;3\
    9259 B14784.198;44218 B14784.177;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B147\
    84.179;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41\
    597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B1478\
    4.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-247263) 67108864, degreeTerms% "12614 1;12620 -\
    1;22276 -1;23732 -1;25402 -1;32779 -1;28385 -1;33232 -1;32803 -1;38752 -1;28783 -1;33589 -1;35\
    305 -1;39350 -1;38537 -1;40415 -1;43976 -1;44233 -1;32301 -1;43886 -1;35320 -1;43996 -1;38856 \
    -1;44203 -1;39388 -1;44257 -1;41028 -1;45191 -1;41619 -1;45364 -1;45327 -1;45520 -1;45387 -1;4\
    5604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12620 B14784.155;22276 B14784.156;23732 B14784.157;25402 B14784.158;32779 B14784.159;28385 B14\
    784.160;33232 B14784.161;32803 B14784.162;38752 B14784.163;28783 B14784.164;33589 B14784.165;3\
    5305 B14784.166;39350 B14784.167;38537 B14784.168;40415 B14784.169;43976 B14784.170;44233 B147\
    84.171;32301 B14784.172;43886 B14784.173;35320 B14784.174;43996 B14784.175;38856 B14784.219;44\
    203 B14784.220;39388 B14784.178;44257 B14784.179;41028 B14784.180;45191 B14784.181;41619 B1478\
    4.182;45364 B14784.183;45327 B14784.221;45520 B14784.185;45387 B14784.222;45604 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-205205) 67108864, degreeTerms% "12614 1;12619 -\
    1;22755 -1;23732 -1;28372 -1;32779 -1;29004 -1;33232 -1;33246 -1;38752 -1;31408 -1;33589 -1;38\
    833 -1;39350 -1;39190 -1;40415 -1;44179 -1;44233 -1;38158 -1;43886 -1;38551 -1;43996 -1;39235 \
    -1;44203 -1;40426 -1;44257 -1;45135 -1;45191 -1;45304 -1;45364 -1;45435 -1;45520 -1;45537 -1;4\
    5604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12619 B14784.155;22755 B14784.188;23732 B14784.157;28372 B14784.189;32779 B14784.159;29004 B14\
    784.190;33232 B14784.161;33246 B14784.191;38752 B14784.163;31408 B14784.192;33589 B14784.165;3\
    8833 B14784.226;39350 B14784.167;39190 B14784.194;40415 B14784.169;44179 B14784.227;44233 B147\
    84.171;38158 B14784.196;43886 B14784.173;38551 B14784.197;43996 B14784.175;39235 B14784.198;44\
    203 B14784.220;40426 B14784.199;44257 B14784.179;45135 B14784.200;45191 B14784.181;45304 B1478\
    4.201;45364 B14784.183;45435 B14784.202;45520 B14784.185;45537 B14784.203;45604 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-334231) 33554432, degreeTerms% "12614 1;12618 -\
    1;22295 -1;25402 -1;28372 -1;32779 -1;23749 -1;32803 -1;33246 -1;38752 -1;32291 -1;35305 -1;38\
    833 -1;39350 -1;43867 -1;43976 -1;44179 -1;44233 -1;28804 -1;35320 -1;38551 -1;43996 -1;33616 \
    -1;39388 -1;40426 -1;44257 -1;41037 -1;41619 -1;45304 -1;45364 -1;45215 -1;45387 -1;45537 -1;4\
    5604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12618 B14784.155;22295 B14784.204;25402 B14784.158;28372 B14784.189;32779 B14784.159;23749 B14\
    784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;32291 B14784.206;35305 B14784.166;3\
    8833 B14784.226;39350 B14784.167;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B147\
    84.171;28804 B14784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;33616 B14784.209;39\
    388 B14784.178;40426 B14784.199;44257 B14784.179;41037 B14784.210;41619 B14784.182;45304 B1478\
    4.201;45364 B14784.183;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1272851) 67108864, degreeTerms% "12614 1;12\
    617 -1;22796 -1;28385 -1;29004 -1;33232 -1;23749 -1;32803 -1;33246 -1;38752 -1;38150 -1;38\
    537 -1;39190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;31457 -1;38856 -1;39235 -1;44\
    203 -1;33616 -1;39388 -1;40426 -1;44257 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45\
    387 -1;45537 -1;45604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12617 B14784.155;22796 B14784.212;28385 B14784.160;29004 B14784.190;33232 B14784.161;23749 B14\
    784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;38150 B14784.213;38537 B14784.168;3\
    9190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B147\
    84.171;31457 B14784.214;38856 B14784.219;39235 B14784.198;44203 B14784.220;33616 B14784.209;39\
    388 B14784.178;40426 B14784.199;44257 B14784.179;45148 B14784.228;45327 B14784.221;45435 B1478\
    4.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-632441) 67108864, degreeTerms% "12614 1;12616 -\
    1;26749 -1;28783 -1;31408 -1;33589 -1;32291 -1;35305 -1;38833 -1;39350 -1;38150 -1;38537 -1;39\
    190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 \
    -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;4\
    5604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12616 B14784.155;26749 B14784.216;28783 B14784.164;31408 B14784.192;33589 B14784.165;32291 B14\
    784.206;35305 B14784.166;38833 B14784.226;39350 B14784.167;38150 B14784.213;38537 B14784.168;3\
    9190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B147\
    84.171;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41\
    619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B1478\
    4.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-133635) 16777216, degreeTerms% "12614 1;12615 -\
    1;26762 -1;32301 -1;38158 -1;43886 -1;28804 -1;35320 -1;38551 -1;43996 -1;31457 -1;38856 -1;39\
    235 -1;44203 -1;33616 -1;39388 -1;40426 -1;44257 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 \
    -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;4\
    5604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12615 B14784.155;26762 B14784.218;32301 B14784.172;38158 B14784.196;43886 B14784.173;28804 B14\
    784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;31457 B14784.214;38856 B14784.219;3\
    9235 B14784.198;44203 B14784.220;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B147\
    84.179;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41\
    619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B1478\
    4.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-927265) 67108864, degreeTerms% "12621 1;12627 -\
    1;22277 -1;23733 -1;25406 -1;32781 -1;28386 -1;33234 -1;32845 -1;38754 -1;28784 -1;33591 -1;35\
    308 -1;39352 -1;38538 -1;40416 -1;43977 -1;44234 -1;32297 -1;43910 -1;35336 -1;44024 -1;38871 \
    -1;44220 -1;39432 -1;44289 -1;41033 -1;45192 -1;41624 -1;45365 -1;45345 -1;45521 -1;45405 -1;4\
    5605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12627 B14784.155;22277 B14784.156;23733 B14784.157;25406 B14784.158;32781 B14784.159;28386 B14\
    784.160;33234 B14784.161;32845 B14784.162;38754 B14784.163;28784 B14784.164;33591 B14784.165;3\
    5308 B14784.166;39352 B14784.167;38538 B14784.168;40416 B14784.169;43977 B14784.170;44234 B147\
    84.171;32297 B14784.172;43910 B14784.173;35336 B14784.174;44024 B14784.175;38871 B14784.176;44\
    220 B14784.177;39432 B14784.178;44289 B14784.179;41033 B14784.180;45192 B14784.181;41624 B1478\
    4.182;45365 B14784.183;45345 B14784.184;45521 B14784.185;45405 B14784.186;45605 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-202033) 16777216, degreeTerms% "12621 1;12626 -\
    1;22756 -1;23733 -1;28413 -1;32781 -1;29005 -1;33234 -1;33296 -1;38754 -1;31410 -1;33591 -1;38\
    835 -1;39352 -1;39192 -1;40416 -1;44181 -1;44234 -1;38148 -1;43910 -1;38596 -1;44024 -1;39253 \
    -1;44220 -1;40458 -1;44289 -1;45136 -1;45192 -1;45305 -1;45365 -1;45436 -1;45521 -1;45557 -1;4\
    5605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12626 B14784.155;22756 B14784.188;23733 B14784.157;28413 B14784.189;32781 B14784.159;29005 B14\
    784.190;33234 B14784.161;33296 B14784.191;38754 B14784.163;31410 B14784.192;33591 B14784.165;3\
    8835 B14784.226;39352 B14784.167;39192 B14784.194;40416 B14784.169;44181 B14784.227;44234 B147\
    84.171;38148 B14784.196;43910 B14784.173;38596 B14784.197;44024 B14784.175;39253 B14784.198;44\
    220 B14784.177;40458 B14784.199;44289 B14784.179;45136 B14784.200;45192 B14784.181;45305 B1478\
    4.201;45365 B14784.183;45436 B14784.202;45521 B14784.185;45557 B14784.203;45605 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1810479) 67108864, degreeTerms% "12621 1;12\
    625 -1;22322 -1;25406 -1;28413 -1;32781 -1;23772 -1;32845 -1;33296 -1;38754 -1;32324 -1;35\
    308 -1;38835 -1;39352 -1;43868 -1;43977 -1;44181 -1;44234 -1;28830 -1;35336 -1;38596 -1;44\
    024 -1;33658 -1;39432 -1;40458 -1;44289 -1;41057 -1;41624 -1;45305 -1;45365 -1;45260 -1;45\
    405 -1;45557 -1;45605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12625 B14784.155;22322 B14784.204;25406 B14784.158;28413 B14784.189;32781 B14784.159;23772 B14\
    784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;32324 B14784.206;35308 B14784.166;3\
    8835 B14784.226;39352 B14784.167;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B147\
    84.171;28830 B14784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;33658 B14784.209;39\
    432 B14784.178;40458 B14784.199;44289 B14784.179;41057 B14784.210;41624 B14784.182;45305 B1478\
    4.201;45365 B14784.183;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-142845) 8388608, degreeTerms% "12621 1;1262\
    4 -1;22805 -1;28386 -1;29005 -1;33234 -1;23772 -1;32845 -1;33296 -1;38754 -1;38151 -1;3853\
    8 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;31469 -1;38871 -1;39253 -1;4422\
    0 -1;33658 -1;39432 -1;40458 -1;44289 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;4540\
    5 -1;45557 -1;45605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12624 B14784.155;22805 B14784.212;28386 B14784.160;29005 B14784.190;33234 B14784.161;23772 B14\
    784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;38151 B14784.213;38538 B14784.168;3\
    9192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B147\
    84.171;31469 B14784.214;38871 B14784.176;39253 B14784.198;44220 B14784.177;33658 B14784.209;39\
    432 B14784.178;40458 B14784.199;44289 B14784.179;45164 B14784.215;45345 B14784.184;45436 B1478\
    4.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1494739) 67108864, degreeTerms% "12621 1;1\
    2623 -1;26750 -1;28784 -1;31410 -1;33591 -1;32324 -1;35308 -1;38835 -1;39352 -1;38151 -1;3\
    8538 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;38894 -1;41033 -1;45136 -1;4\
    5192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;4\
    5405 -1;45557 -1;45605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12623 B14784.155;26750 B14784.216;28784 B14784.164;31410 B14784.192;33591 B14784.165;32324 B14\
    784.206;35308 B14784.166;38835 B14784.226;39352 B14784.167;38151 B14784.213;38538 B14784.168;3\
    9192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B147\
    84.171;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41\
    624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B1478\
    4.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1778463) 67108864, degreeTerms% "12621 1;1\
    2622 -1;26736 -1;32297 -1;38148 -1;43910 -1;28830 -1;35336 -1;38596 -1;44024 -1;31469 -1;3\
    8871 -1;39253 -1;44220 -1;33658 -1;39432 -1;40458 -1;44289 -1;38894 -1;41033 -1;45136 -1;4\
    5192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;4\
    5405 -1;45557 -1;45605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12622 B14784.155;26736 B14784.218;32297 B14784.172;38148 B14784.196;43910 B14784.173;28830 B14\
    784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;31469 B14784.214;38871 B14784.176;3\
    9253 B14784.198;44220 B14784.177;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B147\
    84.179;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41\
    624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B1478\
    4.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;1\
    2631 -1;22278 -1;23734 -1;25403 -1;32782 -2;28382 -1;33235 -1;38755 -1;28785 -1;33595 -1;3\
    5306 -2;39355 -2;38540 -1;40418 -1;43978 -2;44236 -2;32299 -1;43869 -1;38837 -1;44182 -1;4\
    1029 -1;45194 -1;41620 -1;45367 -2;45307 -1;45522 -1;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14\
    784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;3\
    5306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B147\
    84.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44\
    182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B1478\
    4.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 \
    -1;22761 -1;23734 -1;28382 -1;32782 -1;29008 -1;33235 -2;38755 -1;31417 -1;33595 -1;38837 -1;3\
    9355 -1;39197 -2;40418 -2;44182 -2;44236 -2;38153 -1;43869 -1;38540 -1;43978 -1;45138 -1;4519\
    4 -1;45307 -1;45367 -1;45437 -1;45522 -2;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14\
    784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;3\
    8837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B147\
    84.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44\
    182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B1478\
    4.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;1\
    2631 -1;22278 -1;25403 -1;28382 -1;32782 -2;23734 -1;33235 -1;38755 -1;32299 -1;35306 -2;3\
    8837 -1;39355 -2;43869 -1;43978 -2;44182 -1;44236 -2;28785 -1;38540 -1;33595 -1;40418 -1;4\
    1029 -1;41620 -1;45307 -1;45367 -2;45194 -1;45522 -1;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14\
    784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;3\
    5306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B147\
    84.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44\
    182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B1478\
    4.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 \
    -1;22761 -1;28382 -1;29008 -1;33235 -2;23734 -1;32782 -1;38755 -1;38153 -1;38540 -1;39197 -2;4\
    0418 -2;43869 -1;43978 -1;44182 -2;44236 -2;31417 -1;38837 -1;33595 -1;39355 -1;45138 -1;4530\
    7 -1;45437 -1;45522 -2;45194 -1;45367 -1;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14\
    784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;3\
    8837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B147\
    84.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44\
    182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B1478\
    4.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14896
end
end

/- ENReplay.Batches.Degree.B0233 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 \
    -1;26751 -1;28785 -1;31417 -1;33595 -1;32299 -1;35306 -1;38837 -1;39355 -1;38153 -1;38540 -1;3\
    9197 -1;40418 -1;43869 -1;43978 -1;44182 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;4162\
    0 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14\
    784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;3\
    9197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B147\
    84.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41\
    620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B1478\
    4.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 \
    -1;26751 -1;32299 -1;38153 -1;43869 -1;28785 -1;35306 -1;38540 -1;43978 -1;31417 -1;38837 -1;3\
    9197 -1;44182 -1;33595 -1;39355 -1;40418 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;4162\
    0 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14\
    784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;3\
    9197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B147\
    84.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41\
    620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B1478\
    4.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-186889) 16777216, degreeTerms% "12632 1;12638 -\
    1;22279 -1;23735 -1;25404 -1;32783 -1;28387 -1;33238 -1;32820 -1;38757 -1;28780 -1;33592 -1;35\
    304 -1;39353 -1;38542 -1;40419 -1;43979 -1;44237 -1;32300 -1;43893 -1;35313 -1;44005 -1;38863 \
    -1;44211 -1;39397 -1;44264 -1;41027 -1;45193 -1;41602 -1;45366 -1;45334 -1;45523 -1;45394 -1;4\
    5607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12638 B14784.155;22279 B14784.156;23735 B14784.157;25404 B14784.158;32783 B14784.159;28387 B14\
    784.160;33238 B14784.161;32820 B14784.162;38757 B14784.163;28780 B14784.164;33592 B14784.165;3\
    5304 B14784.166;39353 B14784.167;38542 B14784.168;40419 B14784.169;43979 B14784.170;44237 B147\
    84.171;32300 B14784.172;43893 B14784.173;35313 B14784.174;44005 B14784.175;38863 B14784.219;44\
    211 B14784.220;39397 B14784.178;44264 B14784.179;41027 B14784.180;45193 B14784.181;41602 B1478\
    4.230;45366 B14784.183;45334 B14784.221;45523 B14784.185;45394 B14784.222;45607 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-712917) 33554432, degreeTerms% "12632 1;12637 -\
    1;22762 -1;23735 -1;28399 -1;32783 -1;29013 -1;33238 -1;33273 -1;38757 -1;31414 -1;33592 -1;38\
    836 -1;39353 -1;39199 -1;40419 -1;44183 -1;44237 -1;38167 -1;43893 -1;38578 -1;44005 -1;39248 \
    -1;44211 -1;40443 -1;44264 -1;45137 -1;45193 -1;45306 -1;45366 -1;45438 -1;45523 -1;45543 -1;4\
    5607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12637 B14784.155;22762 B14784.188;23735 B14784.157;28399 B14784.189;32783 B14784.159;29013 B14\
    784.190;33238 B14784.161;33273 B14784.191;38757 B14784.163;31414 B14784.192;33592 B14784.165;3\
    8836 B14784.193;39353 B14784.167;39199 B14784.194;40419 B14784.169;44183 B14784.195;44237 B147\
    84.171;38167 B14784.196;43893 B14784.173;38578 B14784.197;44005 B14784.175;39248 B14784.198;44\
    211 B14784.220;40443 B14784.199;44264 B14784.179;45137 B14784.200;45193 B14784.181;45306 B1478\
    4.201;45366 B14784.183;45438 B14784.202;45523 B14784.185;45543 B14784.203;45607 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1082883) 67108864, degreeTerms% "12632 1;12\
    636 -1;22302 -1;25404 -1;28399 -1;32783 -1;23757 -1;32820 -1;33273 -1;38757 -1;32272 -1;35\
    304 -1;38836 -1;39353 -1;43870 -1;43979 -1;44183 -1;44237 -1;28812 -1;35313 -1;38578 -1;44\
    005 -1;33633 -1;39397 -1;40443 -1;44264 -1;41010 -1;41602 -1;45306 -1;45366 -1;45224 -1;45\
    394 -1;45543 -1;45607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12636 B14784.155;22302 B14784.204;25404 B14784.158;28399 B14784.189;32783 B14784.159;23757 B14\
    784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;32272 B14784.206;35304 B14784.166;3\
    8836 B14784.193;39353 B14784.167;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B147\
    84.171;28812 B14784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;33633 B14784.209;39\
    397 B14784.178;40443 B14784.199;44264 B14784.179;41010 B14784.210;41602 B14784.230;45306 B1478\
    4.201;45366 B14784.183;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1438575) 67108864, degreeTerms% "12632 1;12\
    635 -1;22800 -1;28387 -1;29013 -1;33238 -1;23757 -1;32820 -1;33273 -1;38757 -1;38155 -1;38\
    542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;31462 -1;38863 -1;39248 -1;44\
    211 -1;33633 -1;39397 -1;40443 -1;44264 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45\
    394 -1;45543 -1;45607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12635 B14784.155;22800 B14784.212;28387 B14784.160;29013 B14784.190;33238 B14784.161;23757 B14\
    784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;38155 B14784.213;38542 B14784.168;3\
    9199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B147\
    84.171;31462 B14784.214;38863 B14784.219;39248 B14784.198;44211 B14784.220;33633 B14784.209;39\
    397 B14784.178;40443 B14784.199;44264 B14784.179;45146 B14784.215;45334 B14784.221;45438 B1478\
    4.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2408979) 67108864, degreeTerms% "12632 1;12\
    634 -1;26721 -1;28780 -1;31414 -1;33592 -1;32272 -1;35304 -1;38836 -1;39353 -1;38155 -1;38\
    542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;38882 -1;41027 -1;45137 -1;45\
    193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45\
    394 -1;45543 -1;45607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12634 B14784.155;26721 B14784.216;28780 B14784.164;31414 B14784.192;33592 B14784.165;32272 B14\
    784.206;35304 B14784.166;38836 B14784.193;39353 B14784.167;38155 B14784.213;38542 B14784.168;3\
    9199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B147\
    84.171;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41\
    602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B1478\
    4.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2329967) 67108864, degreeTerms% "12632 1;12\
    633 -1;26766 -1;32300 -1;38167 -1;43893 -1;28812 -1;35313 -1;38578 -1;44005 -1;31462 -1;38\
    863 -1;39248 -1;44211 -1;33633 -1;39397 -1;40443 -1;44264 -1;38882 -1;41027 -1;45137 -1;45\
    193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45\
    394 -1;45543 -1;45607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12633 B14784.155;26766 B14784.218;32300 B14784.172;38167 B14784.196;43893 B14784.173;28812 B14\
    784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;31462 B14784.214;38863 B14784.219;3\
    9248 B14784.198;44211 B14784.220;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B147\
    84.179;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41\
    602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B1478\
    4.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-539819) 67108864, degreeTerms% "12639 1;12645 -\
    1;22280 -1;23736 -1;25407 -1;32785 -1;28383 -1;33236 -1;32838 -1;38759 -1;28781 -1;33593 -1;35\
    307 -1;39357 -1;38539 -1;40417 -1;43981 -1;44238 -1;32302 -1;43904 -1;35338 -1;44016 -1;38862 \
    -1;44210 -1;39418 -1;44278 -1;41031 -1;45195 -1;41622 -1;45368 -1;45341 -1;45524 -1;45401 -1;4\
    5608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12645 B14784.155;22280 B14784.156;23736 B14784.157;25407 B14784.158;32785 B14784.159;28383 B14\
    784.160;33236 B14784.161;32838 B14784.162;38759 B14784.163;28781 B14784.164;33593 B14784.165;3\
    5307 B14784.166;39357 B14784.167;38539 B14784.168;40417 B14784.169;43981 B14784.170;44238 B147\
    84.171;32302 B14784.172;43904 B14784.173;35338 B14784.174;44016 B14784.175;38862 B14784.176;44\
    210 B14784.177;39418 B14784.178;44278 B14784.179;41031 B14784.180;45195 B14784.181;41622 B1478\
    4.182;45368 B14784.183;45341 B14784.184;45524 B14784.185;45401 B14784.186;45608 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-129965) 16777216, degreeTerms% "12639 1;12644 -\
    1;22763 -1;23736 -1;28416 -1;32785 -1;29009 -1;33236 -1;33291 -1;38759 -1;31415 -1;33593 -1;38\
    838 -1;39357 -1;39196 -1;40417 -1;44185 -1;44238 -1;38169 -1;43904 -1;38591 -1;44016 -1;39227 \
    -1;44210 -1;40455 -1;44278 -1;45139 -1;45195 -1;45308 -1;45368 -1;45439 -1;45524 -1;45552 -1;4\
    5608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12644 B14784.155;22763 B14784.188;23736 B14784.157;28416 B14784.189;32785 B14784.159;29009 B14\
    784.190;33236 B14784.161;33291 B14784.191;38759 B14784.163;31415 B14784.192;33593 B14784.165;3\
    8838 B14784.226;39357 B14784.167;39196 B14784.194;40417 B14784.169;44185 B14784.227;44238 B147\
    84.171;38169 B14784.196;43904 B14784.173;38591 B14784.197;44016 B14784.175;39227 B14784.198;44\
    210 B14784.177;40455 B14784.199;44278 B14784.179;45139 B14784.200;45195 B14784.181;45308 B1478\
    4.201;45368 B14784.183;45439 B14784.202;45524 B14784.185;45552 B14784.203;45608 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-830329) 67108864, degreeTerms% "12639 1;12\
    643 -1;22317 -1;25407 -1;28416 -1;32785 -1;23767 -1;32838 -1;33291 -1;38759 -1;32312 -1;35\
    307 -1;38838 -1;39357 -1;43871 -1;43981 -1;44185 -1;44238 -1;28839 -1;35338 -1;38591 -1;44\
    016 -1;33651 -1;39418 -1;40455 -1;44278 -1;41059 -1;41622 -1;45308 -1;45368 -1;45254 -1;45\
    401 -1;45552 -1;45608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12643 B14784.155;22317 B14784.204;25407 B14784.158;28416 B14784.189;32785 B14784.159;23767 B14\
    784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;32312 B14784.206;35307 B14784.166;3\
    8838 B14784.226;39357 B14784.167;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B147\
    84.171;28839 B14784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;33651 B14784.209;39\
    418 B14784.178;40455 B14784.199;44278 B14784.179;41059 B14784.210;41622 B14784.182;45308 B1478\
    4.201;45368 B14784.183;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-238789) 16777216, degreeTerms% "12639 1;12\
    642 -1;22778 -1;28383 -1;29009 -1;33236 -1;23767 -1;32838 -1;33291 -1;38759 -1;38152 -1;38\
    539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;31444 -1;38862 -1;39227 -1;44\
    210 -1;33651 -1;39418 -1;40455 -1;44278 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45\
    401 -1;45552 -1;45608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12642 B14784.155;22778 B14784.212;28383 B14784.160;29009 B14784.190;33236 B14784.161;23767 B14\
    784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;38152 B14784.213;38539 B14784.168;3\
    9196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B147\
    84.171;31444 B14784.214;38862 B14784.176;39227 B14784.198;44210 B14784.177;33651 B14784.209;39\
    418 B14784.178;40455 B14784.199;44278 B14784.179;45170 B14784.215;45341 B14784.184;45439 B1478\
    4.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-356863) 33554432, degreeTerms% "12639 1;12\
    641 -1;26730 -1;28781 -1;31415 -1;33593 -1;32312 -1;35307 -1;38838 -1;39357 -1;38152 -1;38\
    539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;38891 -1;41031 -1;45139 -1;45\
    195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45\
    401 -1;45552 -1;45608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12641 B14784.155;26730 B14784.216;28781 B14784.164;31415 B14784.192;33593 B14784.165;32312 B14\
    784.206;35307 B14784.166;38838 B14784.226;39357 B14784.167;38152 B14784.213;38539 B14784.168;3\
    9196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B147\
    84.171;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41\
    622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B1478\
    4.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-525099) 33554432, degreeTerms% "12639 1;12\
    640 -1;26771 -1;32302 -1;38169 -1;43904 -1;28839 -1;35338 -1;38591 -1;44016 -1;31444 -1;38\
    862 -1;39227 -1;44210 -1;33651 -1;39418 -1;40455 -1;44278 -1;38891 -1;41031 -1;45139 -1;45\
    195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45\
    401 -1;45552 -1;45608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12640 B14784.155;26771 B14784.218;32302 B14784.172;38169 B14784.196;43904 B14784.173;28839 B14\
    784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;31444 B14784.214;38862 B14784.176;3\
    9227 B14784.198;44210 B14784.177;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B147\
    84.179;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41\
    622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B1478\
    4.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 \
    -1;22281 -1;23737 -1;25392 -1;32786 -2;28388 -1;33250 -1;38760 -1;28786 -1;33596 -1;35292 -2;3\
    9358 -2;38555 -1;40428 -1;43982 -2;44239 -2;32276 -1;43873 -1;38839 -1;44186 -1;40992 -1;4519\
    6 -1;41588 -1;45369 -2;45309 -1;45525 -1;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14\
    784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;3\
    5292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B147\
    84.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44\
    186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B1478\
    4.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 \
    -1;22788 -1;23737 -1;28388 -1;32786 -1;29035 -1;33250 -2;38760 -1;31445 -1;33596 -1;38839 -1;3\
    9358 -1;39239 -2;40428 -2;44186 -2;44239 -2;38162 -1;43873 -1;38555 -1;43982 -1;45128 -1;4519\
    6 -1;45309 -1;45369 -1;45440 -1;45525 -2;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14\
    784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;3\
    8839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B147\
    84.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44\
    186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B1478\
    4.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 -\
    1;22281 -1;25392 -1;28388 -1;32786 -2;23737 -1;33250 -1;38760 -1;32276 -1;35292 -2;38839 -1;39\
    358 -2;43873 -1;43982 -2;44186 -1;44239 -2;28786 -1;38555 -1;33596 -1;40428 -1;40992 -1;41588 \
    -1;45309 -1;45369 -2;45196 -1;45525 -1;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14\
    784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;3\
    5292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B147\
    84.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44\
    186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B1478\
    4.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 -\
    1;22788 -1;28388 -1;29035 -1;33250 -2;23737 -1;32786 -1;38760 -1;38162 -1;38555 -1;39239 -2;40\
    428 -2;43873 -1;43982 -1;44186 -2;44239 -2;31445 -1;38839 -1;33596 -1;39358 -1;45128 -1;45309 \
    -1;45440 -1;45525 -2;45196 -1;45369 -1;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14\
    784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;3\
    8839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B147\
    84.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44\
    186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B1478\
    4.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -\
    1;26752 -1;28786 -1;31445 -1;33596 -1;32276 -1;35292 -1;38839 -1;39358 -1;38162 -1;38555 -1;39\
    239 -1;40428 -1;43873 -1;43982 -1;44186 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 \
    -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14\
    784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;3\
    9239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B147\
    84.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41\
    588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B1478\
    4.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -\
    1;26752 -1;32276 -1;38162 -1;43873 -1;28786 -1;35292 -1;38555 -1;43982 -1;31445 -1;38839 -1;39\
    239 -1;44186 -1;33596 -1;39358 -1;40428 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 \
    -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14\
    784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;3\
    9239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B147\
    84.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41\
    588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B1478\
    4.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1934855) 67108864, degreeTerms% "12650 1;12\
    656 -1;22282 -1;23738 -1;25394 -1;32787 -1;28369 -1;33240 -1;32790 -1;38761 -1;28787 -1;33\
    597 -1;35295 -1;39360 -1;38545 -1;40421 -1;43983 -1;44241 -1;32277 -1;43876 -1;35297 -1;43\
    985 -1;38842 -1;44189 -1;39362 -1;44243 -1;40996 -1;45197 -1;41592 -1;45370 -1;45315 -1;45\
    526 -1;45375 -1;45610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12656 B14784.155;22282 B14784.156;23738 B14784.157;25394 B14784.158;32787 B14784.159;28369 B14\
    784.160;33240 B14784.161;32790 B14784.162;38761 B14784.163;28787 B14784.164;33597 B14784.165;3\
    5295 B14784.166;39360 B14784.167;38545 B14784.168;40421 B14784.169;43983 B14784.170;44241 B147\
    84.171;32277 B14784.172;43876 B14784.173;35297 B14784.174;43985 B14784.175;38842 B14784.219;44\
    189 B14784.220;39362 B14784.178;44243 B14784.179;40996 B14784.180;45197 B14784.181;41592 B1478\
    4.182;45370 B14784.183;45315 B14784.221;45526 B14784.185;45375 B14784.222;45610 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-914027) 33554432, degreeTerms% "12650 1;12655 -\
    1;22789 -1;23738 -1;28394 -1;32787 -1;29020 -1;33240 -1;33253 -1;38761 -1;31446 -1;33597 -1;38\
    840 -1;39360 -1;39232 -1;40421 -1;44187 -1;44241 -1;38164 -1;43876 -1;38558 -1;43985 -1;39205 \
    -1;44189 -1;40431 -1;44243 -1;45131 -1;45197 -1;45310 -1;45370 -1;45441 -1;45526 -1;45528 -1;4\
    5610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12655 B14784.155;22789 B14784.188;23738 B14784.157;28394 B14784.189;32787 B14784.159;29020 B14\
    784.231;33240 B14784.161;33253 B14784.191;38761 B14784.163;31446 B14784.192;33597 B14784.165;3\
    8840 B14784.193;39360 B14784.167;39232 B14784.194;40421 B14784.169;44187 B14784.195;44241 B147\
    84.171;38164 B14784.223;43876 B14784.173;38558 B14784.197;43985 B14784.175;39205 B14784.198;44\
    189 B14784.220;40431 B14784.199;44243 B14784.179;45131 B14784.224;45197 B14784.181;45310 B1478\
    4.201;45370 B14784.183;45441 B14784.202;45526 B14784.185;45528 B14784.203;45610 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1560703) 67108864, degreeTerms% "12650 1;12\
    654 -1;22285 -1;25394 -1;28394 -1;32787 -1;23740 -1;32790 -1;33253 -1;38761 -1;32284 -1;35\
    295 -1;38840 -1;39360 -1;43874 -1;43983 -1;44187 -1;44241 -1;28793 -1;35297 -1;38558 -1;43\
    985 -1;33600 -1;39362 -1;40431 -1;44243 -1;40998 -1;41592 -1;45310 -1;45370 -1;45202 -1;45\
    375 -1;45528 -1;45610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12654 B14784.155;22285 B14784.204;25394 B14784.158;28394 B14784.189;32787 B14784.159;23740 B14\
    784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;32284 B14784.206;35295 B14784.166;3\
    8840 B14784.193;39360 B14784.167;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B147\
    84.171;28793 B14784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;33600 B14784.209;39\
    362 B14784.178;40431 B14784.199;44243 B14784.179;40998 B14784.210;41592 B14784.182;45310 B1478\
    4.201;45370 B14784.183;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1971601) 67108864, degreeTerms% "12650 1;12\
    653 -1;22767 -1;28369 -1;29020 -1;33240 -1;23740 -1;32790 -1;33253 -1;38761 -1;38158 -1;38\
    545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;31421 -1;38842 -1;39205 -1;44\
    189 -1;33600 -1;39362 -1;40431 -1;44243 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45\
    375 -1;45528 -1;45610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12653 B14784.155;22767 B14784.212;28369 B14784.160;29020 B14784.231;33240 B14784.161;23740 B14\
    784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;38158 B14784.213;38545 B14784.168;3\
    9232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B147\
    84.171;31421 B14784.214;38842 B14784.219;39205 B14784.198;44189 B14784.220;33600 B14784.209;39\
    362 B14784.178;40431 B14784.199;44243 B14784.179;45135 B14784.215;45315 B14784.221;45441 B1478\
    4.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1849137) 67108864, degreeTerms% "12650 1;12\
    652 -1;26753 -1;28787 -1;31446 -1;33597 -1;32284 -1;35295 -1;38840 -1;39360 -1;38158 -1;38\
    545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;38904 -1;40996 -1;45131 -1;45\
    197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45\
    375 -1;45528 -1;45610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12652 B14784.155;26753 B14784.216;28787 B14784.164;31446 B14784.192;33597 B14784.165;32284 B14\
    784.206;35295 B14784.166;38840 B14784.193;39360 B14784.167;38158 B14784.213;38545 B14784.168;3\
    9232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B147\
    84.171;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41\
    592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B1478\
    4.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2625865) 67108864, degreeTerms% "12650 1;12\
    651 -1;26755 -1;32277 -1;38164 -1;43876 -1;28793 -1;35297 -1;38558 -1;43985 -1;31421 -1;38\
    842 -1;39205 -1;44189 -1;33600 -1;39362 -1;40431 -1;44243 -1;38904 -1;40996 -1;45131 -1;45\
    197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45\
    375 -1;45528 -1;45610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12651 B14784.155;26755 B14784.218;32277 B14784.172;38164 B14784.223;43876 B14784.173;28793 B14\
    784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;31421 B14784.214;38842 B14784.219;3\
    9205 B14784.198;44189 B14784.220;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B147\
    84.179;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41\
    592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B1478\
    4.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-865989) 67108864, degreeTerms% "12657 1;12\
    663 -1;22283 -1;23739 -1;25395 -1;32789 -1;28389 -1;33252 -1;32794 -1;38763 -1;28788 -1;33\
    599 -1;35294 -1;39361 -1;38557 -1;40430 -1;43984 -1;44242 -1;32266 -1;43879 -1;35296 -1;43\
    988 -1;38845 -1;44194 -1;39365 -1;44248 -1;40993 -1;45198 -1;41589 -1;45371 -1;45317 -1;45\
    527 -1;45377 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12663 B14784.155;22283 B14784.156;23739 B14784.157;25395 B14784.158;32789 B14784.159;28389 B14\
    784.160;33252 B14784.161;32794 B14784.162;38763 B14784.163;28788 B14784.164;33599 B14784.165;3\
    5294 B14784.166;39361 B14784.167;38557 B14784.168;40430 B14784.169;43984 B14784.170;44242 B147\
    84.171;32266 B14784.172;43879 B14784.173;35296 B14784.174;43988 B14784.175;38845 B14784.219;44\
    194 B14784.220;39365 B14784.178;44248 B14784.179;40993 B14784.180;45198 B14784.181;41589 B1478\
    4.182;45371 B14784.183;45317 B14784.221;45527 B14784.185;45377 B14784.222;45611 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-288595) 33554432, degreeTerms% "12657 1;12\
    662 -1;22790 -1;23739 -1;28396 -1;32789 -1;29036 -1;33252 -1;33259 -1;38763 -1;31447 -1;33\
    599 -1;38841 -1;39361 -1;39240 -1;40430 -1;44188 -1;44242 -1;38168 -1;43879 -1;38563 -1;43\
    988 -1;39244 -1;44194 -1;40437 -1;44248 -1;45130 -1;45198 -1;45311 -1;45371 -1;45442 -1;45\
    527 -1;45531 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12662 B14784.155;22790 B14784.188;23739 B14784.157;28396 B14784.189;32789 B14784.159;29036 B14\
    784.190;33252 B14784.161;33259 B14784.191;38763 B14784.163;31447 B14784.192;33599 B14784.165;3\
    8841 B14784.193;39361 B14784.167;39240 B14784.194;40430 B14784.169;44188 B14784.195;44242 B147\
    84.171;38168 B14784.223;43879 B14784.173;38563 B14784.197;43988 B14784.175;39244 B14784.198;44\
    194 B14784.220;40437 B14784.199;44248 B14784.179;45130 B14784.224;45198 B14784.181;45311 B1478\
    4.201;45371 B14784.183;45442 B14784.202;45527 B14784.185;45531 B14784.203;45611 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-75679) 8388608, degreeTerms% "12657 1;1266\
    1 -1;22288 -1;25395 -1;28396 -1;32789 -1;23743 -1;32794 -1;33259 -1;38763 -1;32283 -1;3529\
    4 -1;38841 -1;39361 -1;43875 -1;43984 -1;44188 -1;44242 -1;28790 -1;35296 -1;38563 -1;4398\
    8 -1;33603 -1;39365 -1;40437 -1;44248 -1;40997 -1;41589 -1;45311 -1;45371 -1;45204 -1;4537\
    7 -1;45531 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12661 B14784.155;22288 B14784.204;25395 B14784.158;28396 B14784.189;32789 B14784.159;23743 B14\
    784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;32283 B14784.206;35294 B14784.166;3\
    8841 B14784.193;39361 B14784.167;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B147\
    84.171;28790 B14784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;33603 B14784.209;39\
    365 B14784.178;40437 B14784.199;44248 B14784.179;40997 B14784.210;41589 B14784.182;45311 B1478\
    4.201;45371 B14784.183;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-218493) 16777216, degreeTerms% "12657 1;12\
    660 -1;22792 -1;28389 -1;29036 -1;33252 -1;23743 -1;32794 -1;33259 -1;38763 -1;38163 -1;38\
    557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;31448 -1;38845 -1;39244 -1;44\
    194 -1;33603 -1;39365 -1;40437 -1;44248 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45\
    377 -1;45531 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12660 B14784.155;22792 B14784.212;28389 B14784.160;29036 B14784.190;33252 B14784.161;23743 B14\
    784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;38163 B14784.213;38557 B14784.168;3\
    9240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B147\
    84.171;31448 B14784.214;38845 B14784.219;39244 B14784.198;44194 B14784.220;33603 B14784.209;39\
    365 B14784.178;40437 B14784.199;44248 B14784.179;45132 B14784.215;45317 B14784.221;45442 B1478\
    4.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-182451) 16777216, degreeTerms% "12657 1;12\
    659 -1;26754 -1;28788 -1;31447 -1;33599 -1;32283 -1;35294 -1;38841 -1;39361 -1;38163 -1;38\
    557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;38881 -1;40993 -1;45130 -1;45\
    198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45\
    377 -1;45531 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12659 B14784.155;26754 B14784.216;28788 B14784.164;31447 B14784.192;33599 B14784.165;32283 B14\
    784.206;35294 B14784.166;38841 B14784.193;39361 B14784.167;38163 B14784.213;38557 B14784.168;3\
    9240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B147\
    84.171;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41\
    589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B1478\
    4.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-735977) 67108864, degreeTerms% "12657 1;12\
    658 -1;26722 -1;32266 -1;38168 -1;43879 -1;28790 -1;35296 -1;38563 -1;43988 -1;31448 -1;38\
    845 -1;39244 -1;44194 -1;33603 -1;39365 -1;40437 -1;44248 -1;38881 -1;40993 -1;45130 -1;45\
    198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45\
    377 -1;45531 -1;45611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12658 B14784.155;26722 B14784.218;32266 B14784.172;38168 B14784.223;43879 B14784.173;28790 B14\
    784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;31448 B14784.214;38845 B14784.219;3\
    9244 B14784.198;44194 B14784.220;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B147\
    84.179;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41\
    589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B1478\
    4.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-362961) 33554432, degreeTerms% "12664 1;12670 -\
    1;22286 -1;23741 -1;25397 -1;32792 -1;28395 -1;33255 -1;32796 -1;38765 -1;28794 -1;33602 -1;35\
    300 -1;39364 -1;38559 -1;40433 -1;43986 -1;44245 -1;32280 -1;43880 -1;35299 -1;43990 -1;38849 \
    -1;44197 -1;39369 -1;44251 -1;41003 -1;45203 -1;41594 -1;45376 -1;45319 -1;45529 -1;45379 -1;4\
    5612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12670 B14784.155;22286 B14784.156;23741 B14784.157;25397 B14784.158;32792 B14784.159;28395 B14\
    784.160;33255 B14784.161;32796 B14784.162;38765 B14784.163;28794 B14784.164;33602 B14784.165;3\
    5300 B14784.166;39364 B14784.167;38559 B14784.168;40433 B14784.169;43986 B14784.170;44245 B147\
    84.171;32280 B14784.172;43880 B14784.173;35299 B14784.174;43990 B14784.175;38849 B14784.219;44\
    197 B14784.220;39369 B14784.178;44251 B14784.179;41003 B14784.180;45203 B14784.181;41594 B1478\
    4.230;45376 B14784.183;45319 B14784.221;45529 B14784.185;45379 B14784.222;45612 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-802109) 33554432, degreeTerms% "12664 1;12669 -\
    1;22775 -1;23741 -1;28392 -1;32792 -1;29027 -1;33255 -1;33257 -1;38765 -1;31438 -1;33602 -1;38\
    844 -1;39364 -1;39224 -1;40433 -1;44191 -1;44245 -1;38153 -1;43880 -1;38560 -1;43990 -1;39241 \
    -1;44197 -1;40434 -1;44251 -1;45138 -1;45203 -1;45316 -1;45376 -1;45443 -1;45529 -1;45532 -1;4\
    5612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12669 B14784.155;22775 B14784.188;23741 B14784.157;28392 B14784.189;32792 B14784.159;29027 B14\
    784.190;33255 B14784.161;33257 B14784.191;38765 B14784.163;31438 B14784.192;33602 B14784.165;3\
    8844 B14784.193;39364 B14784.167;39224 B14784.194;40433 B14784.169;44191 B14784.195;44245 B147\
    84.171;38153 B14784.196;43880 B14784.173;38560 B14784.197;43990 B14784.175;39241 B14784.198;44\
    197 B14784.220;40434 B14784.199;44251 B14784.179;45138 B14784.224;45203 B14784.181;45316 B1478\
    4.201;45376 B14784.183;45443 B14784.202;45529 B14784.185;45532 B14784.203;45612 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-141213) 8388608, degreeTerms% "12664 1;1266\
    8 -1;22289 -1;25397 -1;28392 -1;32792 -1;23744 -1;32796 -1;33257 -1;38765 -1;32285 -1;3530\
    0 -1;38844 -1;39364 -1;43877 -1;43986 -1;44191 -1;44245 -1;28791 -1;35299 -1;38560 -1;4399\
    0 -1;33604 -1;39369 -1;40434 -1;44251 -1;41001 -1;41594 -1;45316 -1;45376 -1;45206 -1;4537\
    9 -1;45532 -1;45612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12668 B14784.155;22289 B14784.204;25397 B14784.158;28392 B14784.189;32792 B14784.159;23744 B14\
    784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;32285 B14784.206;35300 B14784.166;3\
    8844 B14784.193;39364 B14784.167;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B147\
    84.171;28791 B14784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;33604 B14784.209;39\
    369 B14784.178;40434 B14784.199;44251 B14784.179;41001 B14784.210;41594 B14784.230;45316 B1478\
    4.201;45376 B14784.183;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1162743) 67108864, degreeTerms% "12664 1;12\
    667 -1;22793 -1;28395 -1;29027 -1;33255 -1;23744 -1;32796 -1;33257 -1;38765 -1;38165 -1;38\
    559 -1;39224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;31449 -1;38849 -1;39241 -1;44\
    197 -1;33604 -1;39369 -1;40434 -1;44251 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45\
    379 -1;45532 -1;45612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12667 B14784.155;22793 B14784.212;28395 B14784.160;29027 B14784.190;33255 B14784.161;23744 B14\
    784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;38165 B14784.213;38559 B14784.168;3\
    9224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B147\
    84.171;31449 B14784.214;38849 B14784.219;39241 B14784.198;44197 B14784.220;33604 B14784.209;39\
    369 B14784.178;40434 B14784.199;44251 B14784.179;45134 B14784.215;45319 B14784.221;45443 B1478\
    4.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-748969) 67108864, degreeTerms% "12664 1;12666 -\
    1;26756 -1;28794 -1;31438 -1;33602 -1;32285 -1;35300 -1;38844 -1;39364 -1;38165 -1;38559 -1;39\
    224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;38890 -1;41003 -1;45138 -1;45203 -1;41001 \
    -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;4\
    5612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12666 B14784.155;26756 B14784.216;28794 B14784.164;31438 B14784.192;33602 B14784.165;32285 B14\
    784.206;35300 B14784.166;38844 B14784.193;39364 B14784.167;38165 B14784.213;38559 B14784.168;3\
    9224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B147\
    84.171;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41\
    594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B1478\
    4.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1535719) 67108864, degreeTerms% "12664 1;12\
    665 -1;26731 -1;32280 -1;38153 -1;43880 -1;28791 -1;35299 -1;38560 -1;43990 -1;31449 -1;38\
    849 -1;39241 -1;44197 -1;33604 -1;39369 -1;40434 -1;44251 -1;38890 -1;41003 -1;45138 -1;45\
    203 -1;41001 -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45\
    379 -1;45532 -1;45612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12665 B14784.155;26731 B14784.218;32280 B14784.172;38153 B14784.196;43880 B14784.173;28791 B14\
    784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;31449 B14784.214;38849 B14784.219;3\
    9241 B14784.198;44197 B14784.220;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B147\
    84.179;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41\
    594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B1478\
    4.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-17279) 2097152, degreeTerms% "12671 1;1267\
    7 -1;22290 -1;23745 -1;25408 -1;32797 -1;28367 -1;33239 -1;32824 -1;38766 -1;28796 -1;3360\
    7 -1;35316 -1;39381 -1;38544 -1;40420 -1;43991 -1;44252 -1;32286 -1;43897 -1;35330 -1;4400\
    9 -1;38839 -1;44186 -1;39400 -1;44267 -1;41034 -1;45207 -1;41625 -1;45380 -1;45336 -1;4553\
    3 -1;45396 -1;45613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12677 B14784.155;22290 B14784.156;23745 B14784.157;25408 B14784.158;32797 B14784.159;28367 B14\
    784.160;33239 B14784.161;32824 B14784.162;38766 B14784.163;28796 B14784.164;33607 B14784.165;3\
    5316 B14784.166;39381 B14784.167;38544 B14784.168;40420 B14784.169;43991 B14784.170;44252 B147\
    84.171;32286 B14784.172;43897 B14784.173;35330 B14784.174;44009 B14784.175;38839 B14784.176;44\
    186 B14784.177;39400 B14784.178;44267 B14784.179;41034 B14784.180;45207 B14784.181;41625 B1478\
    4.182;45380 B14784.183;45336 B14784.221;45533 B14784.185;45396 B14784.222;45613 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-498415) 67108864, degreeTerms% "12671 1;12676 -\
    1;22794 -1;23745 -1;28427 -1;32797 -1;29014 -1;33239 -1;33277 -1;38766 -1;31452 -1;33607 -1;38\
    850 -1;39381 -1;39231 -1;40420 -1;44198 -1;44252 -1;38176 -1;43897 -1;38582 -1;44009 -1;39201 \
    -1;44186 -1;40445 -1;44267 -1;45140 -1;45207 -1;45320 -1;45380 -1;45444 -1;45533 -1;45546 -1;4\
    5613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12676 B14784.155;22794 B14784.188;23745 B14784.157;28427 B14784.189;32797 B14784.159;29014 B14\
    784.231;33239 B14784.161;33277 B14784.191;38766 B14784.163;31452 B14784.192;33607 B14784.165;3\
    8850 B14784.193;39381 B14784.167;39231 B14784.194;40420 B14784.169;44198 B14784.195;44252 B147\
    84.171;38176 B14784.223;43897 B14784.173;38582 B14784.197;44009 B14784.175;39201 B14784.198;44\
    186 B14784.177;40445 B14784.199;44267 B14784.179;45140 B14784.200;45207 B14784.181;45320 B1478\
    4.201;45380 B14784.183;45444 B14784.202;45533 B14784.185;45546 B14784.203;45613 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-731931) 67108864, degreeTerms% "12671 1;12675 -\
    1;22311 -1;25408 -1;28427 -1;32797 -1;23760 -1;32824 -1;33277 -1;38766 -1;32328 -1;35316 -1;38\
    850 -1;39381 -1;43882 -1;43991 -1;44198 -1;44252 -1;28835 -1;35330 -1;38582 -1;44009 -1;33634 \
    -1;39400 -1;40445 -1;44267 -1;41049 -1;41625 -1;45320 -1;45380 -1;45247 -1;45396 -1;45546 -1;4\
    5613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12675 B14784.155;22311 B14784.204;25408 B14784.158;28427 B14784.189;32797 B14784.159;23760 B14\
    784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;32328 B14784.206;35316 B14784.166;3\
    8850 B14784.193;39381 B14784.167;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B147\
    84.171;28835 B14784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;33634 B14784.209;39\
    400 B14784.178;40445 B14784.199;44267 B14784.179;41049 B14784.210;41625 B14784.182;45320 B1478\
    4.201;45380 B14784.183;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-459099) 67108864, degreeTerms% "12671 1;12674 -\
    1;22764 -1;28367 -1;29014 -1;33239 -1;23760 -1;32824 -1;33277 -1;38766 -1;38157 -1;38544 -1;39\
    231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;31418 -1;38839 -1;39201 -1;44186 -1;33634 \
    -1;39400 -1;40445 -1;44267 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;4\
    5613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12674 B14784.155;22764 B14784.212;28367 B14784.160;29014 B14784.231;33239 B14784.161;23760 B14\
    784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;38157 B14784.213;38544 B14784.168;3\
    9231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B147\
    84.171;31418 B14784.214;38839 B14784.176;39201 B14784.198;44186 B14784.177;33634 B14784.209;39\
    400 B14784.178;40445 B14784.199;44267 B14784.179;45167 B14784.215;45336 B14784.221;45444 B1478\
    4.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-151453) 16777216, degreeTerms% "12671 1;12\
    673 -1;26758 -1;28796 -1;31452 -1;33607 -1;32328 -1;35316 -1;38850 -1;39381 -1;38157 -1;38\
    544 -1;39231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;38909 -1;41034 -1;45140 -1;45\
    207 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45\
    396 -1;45546 -1;45613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12673 B14784.155;26758 B14784.216;28796 B14784.164;31452 B14784.192;33607 B14784.165;32328 B14\
    784.206;35316 B14784.166;38850 B14784.193;39381 B14784.167;38157 B14784.213;38544 B14784.168;3\
    9231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B147\
    84.171;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41\
    625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B1478\
    4.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-29527) 4194304, degreeTerms% "12671 1;1267\
    2 -1;26767 -1;32286 -1;38176 -1;43897 -1;28835 -1;35330 -1;38582 -1;44009 -1;31418 -1;3883\
    9 -1;39201 -1;44186 -1;33634 -1;39400 -1;40445 -1;44267 -1;38909 -1;41034 -1;45140 -1;4520\
    7 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;4539\
    6 -1;45546 -1;45613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12672 B14784.155;26767 B14784.218;32286 B14784.172;38176 B14784.223;43897 B14784.173;28835 B14\
    784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;31418 B14784.214;38839 B14784.176;3\
    9201 B14784.198;44186 B14784.177;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B147\
    84.179;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41\
    625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B1478\
    4.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1004635) 67108864, degreeTerms% "12678 1;1\
    2684 -1;22291 -1;23746 -1;25409 -1;32799 -1;28370 -1;33242 -1;32828 -1;38768 -1;28797 -1;3\
    3609 -1;35310 -1;39382 -1;38547 -1;40422 -1;43993 -1;44253 -1;32267 -1;43900 -1;35326 -1;4\
    4012 -1;38845 -1;44194 -1;39403 -1;44272 -1;41007 -1;45208 -1;41598 -1;45381 -1;45338 -1;4\
    5534 -1;45398 -1;45614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12684 B14784.155;22291 B14784.156;23746 B14784.157;25409 B14784.158;32799 B14784.159;28370 B14\
    784.160;33242 B14784.161;32828 B14784.162;38768 B14784.163;28797 B14784.164;33609 B14784.165;3\
    5310 B14784.166;39382 B14784.167;38547 B14784.168;40422 B14784.169;43993 B14784.170;44253 B147\
    84.171;32267 B14784.172;43900 B14784.173;35326 B14784.174;44012 B14784.175;38845 B14784.176;44\
    194 B14784.177;39403 B14784.178;44272 B14784.179;41007 B14784.180;45208 B14784.181;41598 B1478\
    4.182;45381 B14784.183;45338 B14784.221;45534 B14784.185;45398 B14784.222;45614 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-396729) 33554432, degreeTerms% "12678 1;12\
    683 -1;22795 -1;23746 -1;28429 -1;32799 -1;29022 -1;33242 -1;33283 -1;38768 -1;31453 -1;33\
    609 -1;38851 -1;39382 -1;39233 -1;40422 -1;44199 -1;44253 -1;38178 -1;43900 -1;38587 -1;44\
    012 -1;39210 -1;44194 -1;40451 -1;44272 -1;45141 -1;45208 -1;45321 -1;45381 -1;45445 -1;45\
    534 -1;45549 -1;45614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12683 B14784.155;22795 B14784.188;23746 B14784.157;28429 B14784.189;32799 B14784.159;29022 B14\
    784.231;33242 B14784.161;33283 B14784.191;38768 B14784.163;31453 B14784.192;33609 B14784.165;3\
    8851 B14784.193;39382 B14784.167;39233 B14784.194;40422 B14784.169;44199 B14784.195;44253 B147\
    84.171;38178 B14784.223;43900 B14784.173;38587 B14784.197;44012 B14784.175;39210 B14784.198;44\
    194 B14784.177;40451 B14784.199;44272 B14784.179;45141 B14784.224;45208 B14784.181;45321 B1478\
    4.201;45381 B14784.183;45445 B14784.202;45534 B14784.185;45549 B14784.203;45614 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-660121) 33554432, degreeTerms% "12678 1;12\
    682 -1;22314 -1;25409 -1;28429 -1;32799 -1;23763 -1;32828 -1;33283 -1;38768 -1;32326 -1;35\
    310 -1;38851 -1;39382 -1;43883 -1;43993 -1;44199 -1;44253 -1;28823 -1;35326 -1;38587 -1;44\
    012 -1;33637 -1;39403 -1;40451 -1;44272 -1;41043 -1;41598 -1;45321 -1;45381 -1;45249 -1;45\
    398 -1;45549 -1;45614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12682 B14784.155;22314 B14784.204;25409 B14784.158;28429 B14784.189;32799 B14784.159;23763 B14\
    784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;32326 B14784.206;35310 B14784.166;3\
    8851 B14784.193;39382 B14784.167;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B147\
    84.171;28823 B14784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;33637 B14784.209;39\
    403 B14784.178;40451 B14784.199;44272 B14784.179;41043 B14784.210;41598 B14784.182;45321 B1478\
    4.201;45381 B14784.183;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-303957) 33554432, degreeTerms% "12678 1;12\
    681 -1;22771 -1;28370 -1;29022 -1;33242 -1;23763 -1;32828 -1;33283 -1;38768 -1;38159 -1;38\
    547 -1;39233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;31424 -1;38845 -1;39210 -1;44\
    194 -1;33637 -1;39403 -1;40451 -1;44272 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45\
    398 -1;45549 -1;45614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12681 B14784.155;22771 B14784.212;28370 B14784.160;29022 B14784.231;33242 B14784.161;23763 B14\
    784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;38159 B14784.213;38547 B14784.168;3\
    9233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B147\
    84.171;31424 B14784.214;38845 B14784.176;39210 B14784.198;44194 B14784.177;33637 B14784.209;39\
    403 B14784.178;40451 B14784.199;44272 B14784.179;45153 B14784.215;45338 B14784.221;45445 B1478\
    4.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-358147) 33554432, degreeTerms% "12678 1;12680 -\
    1;26759 -1;28797 -1;31453 -1;33609 -1;32326 -1;35310 -1;38851 -1;39382 -1;38159 -1;38547 -1;39\
    233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 \
    -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;4\
    5614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12680 B14784.155;26759 B14784.216;28797 B14784.164;31453 B14784.192;33609 B14784.165;32326 B14\
    784.206;35310 B14784.166;38851 B14784.193;39382 B14784.167;38159 B14784.213;38547 B14784.168;3\
    9233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B147\
    84.171;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41\
    598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B1478\
    4.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-619297) 67108864, degreeTerms% "12678 1;12679 -\
    1;26725 -1;32267 -1;38178 -1;43900 -1;28823 -1;35326 -1;38587 -1;44012 -1;31424 -1;38845 -1;39\
    210 -1;44194 -1;33637 -1;39403 -1;40451 -1;44272 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 \
    -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;4\
    5614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12679 B14784.155;26725 B14784.218;32267 B14784.172;38178 B14784.223;43900 B14784.173;28823 B14\
    784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;31424 B14784.214;38845 B14784.176;3\
    9210 B14784.198;44194 B14784.177;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B147\
    84.179;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41\
    598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B1478\
    4.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 \
    -1;22293 -1;23747 -1;25411 -1;32800 -2;28375 -1;33243 -1;38769 -1;28802 -1;33610 -1;35319 -2;3\
    9383 -2;38548 -1;40423 -1;43994 -2;44254 -2;32293 -1;43884 -1;38843 -1;44190 -1;41036 -1;4521\
    2 -1;41626 -1;45384 -2;45324 -1;45535 -1;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14\
    784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;3\
    5319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B147\
    84.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44\
    190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B1478\
    4.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -\
    1;22768 -1;23747 -1;28375 -1;32800 -1;29017 -1;33243 -2;38769 -1;31422 -1;33610 -1;38843 -1;39\
    383 -1;39204 -2;40423 -2;44190 -2;44254 -2;38160 -1;43884 -1;38548 -1;43994 -1;45145 -1;45212 \
    -1;45324 -1;45384 -1;45446 -1;45535 -2;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14\
    784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;3\
    8843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B147\
    84.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44\
    190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B1478\
    4.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 \
    -1;22293 -1;25411 -1;28375 -1;32800 -2;23747 -1;33243 -1;38769 -1;32293 -1;35319 -2;38843 -1;3\
    9383 -2;43884 -1;43994 -2;44190 -1;44254 -2;28802 -1;38548 -1;33610 -1;40423 -1;41036 -1;4162\
    6 -1;45324 -1;45384 -2;45212 -1;45535 -1;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14\
    784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;3\
    5319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B147\
    84.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44\
    190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B1478\
    4.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -\
    1;22768 -1;28375 -1;29017 -1;33243 -2;23747 -1;32800 -1;38769 -1;38160 -1;38548 -1;39204 -2;40\
    423 -2;43884 -1;43994 -1;44190 -2;44254 -2;31422 -1;38843 -1;33610 -1;39383 -1;45145 -1;45324 \
    -1;45446 -1;45535 -2;45212 -1;45384 -1;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14\
    784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;3\
    8843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B147\
    84.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44\
    190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B1478\
    4.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 \
    -1;26760 -1;28802 -1;31422 -1;33610 -1;32293 -1;35319 -1;38843 -1;39383 -1;38160 -1;38548 -1;3\
    9204 -1;40423 -1;43884 -1;43994 -1;44190 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;4162\
    6 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14\
    784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;3\
    9204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B147\
    84.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41\
    626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B1478\
    4.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 \
    -1;26760 -1;32293 -1;38160 -1;43884 -1;28802 -1;35319 -1;38548 -1;43994 -1;31422 -1;38843 -1;3\
    9204 -1;44190 -1;33610 -1;39383 -1;40423 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;4162\
    6 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14\
    784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;3\
    9204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B147\
    84.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41\
    626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B1478\
    4.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1378355) 67108864, degreeTerms% "12689 1;12\
    695 -1;22294 -1;23748 -1;25414 -1;32802 -1;28376 -1;33245 -1;32830 -1;38771 -1;28803 -1;33\
    612 -1;35324 -1;39385 -1;38549 -1;40424 -1;43995 -1;44255 -1;32289 -1;43901 -1;35332 -1;44\
    014 -1;38848 -1;44196 -1;39407 -1;44275 -1;41041 -1;45213 -1;41630 -1;45385 -1;45339 -1;45\
    536 -1;45399 -1;45616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12695 B14784.155;22294 B14784.156;23748 B14784.157;25414 B14784.158;32802 B14784.159;28376 B14\
    784.160;33245 B14784.161;32830 B14784.162;38771 B14784.163;28803 B14784.164;33612 B14784.165;3\
    5324 B14784.166;39385 B14784.167;38549 B14784.168;40424 B14784.169;43995 B14784.170;44255 B147\
    84.171;32289 B14784.172;43901 B14784.173;35332 B14784.174;44014 B14784.175;38848 B14784.176;44\
    196 B14784.177;39407 B14784.178;44275 B14784.179;41041 B14784.180;45213 B14784.181;41630 B1478\
    4.182;45385 B14784.183;45339 B14784.221;45536 B14784.185;45399 B14784.222;45616 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-398611) 16777216, degreeTerms% "12689 1;12694 -\
    1;22776 -1;23748 -1;28420 -1;32802 -1;29018 -1;33245 -1;33281 -1;38771 -1;31439 -1;33612 -1;38\
    853 -1;39385 -1;39223 -1;40424 -1;44201 -1;44255 -1;38155 -1;43901 -1;38584 -1;44014 -1;39207 \
    -1;44196 -1;40448 -1;44275 -1;45146 -1;45213 -1;45325 -1;45385 -1;45447 -1;45536 -1;45550 -1;4\
    5616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12694 B14784.155;22776 B14784.188;23748 B14784.157;28420 B14784.189;32802 B14784.159;29018 B14\
    784.231;33245 B14784.161;33281 B14784.191;38771 B14784.163;31439 B14784.192;33612 B14784.165;3\
    8853 B14784.193;39385 B14784.167;39223 B14784.194;40424 B14784.169;44201 B14784.195;44255 B147\
    84.171;38155 B14784.196;43901 B14784.173;38584 B14784.197;44014 B14784.175;39207 B14784.198;44\
    196 B14784.177;40448 B14784.199;44275 B14784.179;45146 B14784.200;45213 B14784.181;45325 B1478\
    4.201;45385 B14784.183;45447 B14784.202;45536 B14784.185;45550 B14784.203;45616 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-595061) 16777216, degreeTerms% "12689 1;12\
    693 -1;22315 -1;25414 -1;28420 -1;32802 -1;23764 -1;32830 -1;33281 -1;38771 -1;32329 -1;35\
    324 -1;38853 -1;39385 -1;43885 -1;43995 -1;44201 -1;44255 -1;28828 -1;35332 -1;38584 -1;44\
    014 -1;33638 -1;39407 -1;40448 -1;44275 -1;41052 -1;41630 -1;45325 -1;45385 -1;45251 -1;45\
    399 -1;45550 -1;45616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12693 B14784.155;22315 B14784.204;25414 B14784.158;28420 B14784.189;32802 B14784.159;23764 B14\
    784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;32329 B14784.206;35324 B14784.166;3\
    8853 B14784.193;39385 B14784.167;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B147\
    84.171;28828 B14784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;33638 B14784.209;39\
    407 B14784.178;40448 B14784.199;44275 B14784.179;41052 B14784.210;41630 B14784.182;45325 B1478\
    4.201;45385 B14784.183;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1658315) 67108864, degreeTerms% "12689 1;1\
    2692 -1;22772 -1;28376 -1;29018 -1;33245 -1;23764 -1;32830 -1;33281 -1;38771 -1;38161 -1;3\
    8549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;31425 -1;38848 -1;39207 -1;4\
    4196 -1;33638 -1;39407 -1;40448 -1;44275 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;4\
    5399 -1;45550 -1;45616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12692 B14784.155;22772 B14784.212;28376 B14784.160;29018 B14784.231;33245 B14784.161;23764 B14\
    784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;38161 B14784.213;38549 B14784.168;3\
    9223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B147\
    84.171;31425 B14784.214;38848 B14784.176;39207 B14784.198;44196 B14784.177;33638 B14784.209;39\
    407 B14784.178;40448 B14784.199;44275 B14784.179;45163 B14784.215;45339 B14784.221;45447 B1478\
    4.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1083939) 67108864, degreeTerms% "12689 1;1\
    2691 -1;26761 -1;28803 -1;31439 -1;33612 -1;32329 -1;35324 -1;38853 -1;39385 -1;38161 -1;3\
    8549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;38893 -1;41041 -1;45146 -1;4\
    5213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;4\
    5399 -1;45550 -1;45616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12691 B14784.155;26761 B14784.216;28803 B14784.164;31439 B14784.192;33612 B14784.165;32329 B14\
    784.206;35324 B14784.166;38853 B14784.193;39385 B14784.167;38161 B14784.213;38549 B14784.168;3\
    9223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B147\
    84.171;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41\
    630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B1478\
    4.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3929589) 67108864, degreeTerms% "12689 1;1\
    2690 -1;26734 -1;32289 -1;38155 -1;43901 -1;28828 -1;35332 -1;38584 -1;44014 -1;31425 -1;3\
    8848 -1;39207 -1;44196 -1;33638 -1;39407 -1;40448 -1;44275 -1;38893 -1;41041 -1;45146 -1;4\
    5213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;4\
    5399 -1;45550 -1;45616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12690 B14784.155;26734 B14784.218;32289 B14784.172;38155 B14784.196;43901 B14784.173;28828 B14\
    784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;31425 B14784.214;38848 B14784.176;3\
    9207 B14784.198;44196 B14784.177;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B147\
    84.179;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41\
    630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B1478\
    4.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-173463) 4194304, degreeTerms% "12696 1;12702 -\
    1;22296 -1;23750 -1;25412 -1;32804 -1;28377 -1;33249 -1;32817 -1;38773 -1;28799 -1;33613 -1;35\
    318 -1;39386 -1;38553 -1;40427 -1;43998 -1;44258 -1;32292 -1;43891 -1;35312 -1;44003 -1;38844 \
    -1;44191 -1;39392 -1;44261 -1;41035 -1;45214 -1;41601 -1;45386 -1;45331 -1;45538 -1;45391 -1;4\
    5617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12702 B14784.155;22296 B14784.156;23750 B14784.157;25412 B14784.158;32804 B14784.159;28377 B14\
    784.160;33249 B14784.161;32817 B14784.162;38773 B14784.163;28799 B14784.164;33613 B14784.165;3\
    5318 B14784.166;39386 B14784.167;38553 B14784.168;40427 B14784.169;43998 B14784.170;44258 B147\
    84.171;32292 B14784.172;43891 B14784.173;35312 B14784.174;44003 B14784.175;38844 B14784.176;44\
    191 B14784.177;39392 B14784.178;44261 B14784.179;41035 B14784.180;45214 B14784.181;41601 B1478\
    4.230;45386 B14784.183;45331 B14784.221;45538 B14784.185;45391 B14784.222;45617 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2739667) 67108864, degreeTerms% "12696 1;1\
    2701 -1;22797 -1;23750 -1;28402 -1;32804 -1;29021 -1;33249 -1;33270 -1;38773 -1;31454 -1;3\
    3613 -1;38854 -1;39386 -1;39237 -1;40427 -1;44204 -1;44258 -1;38171 -1;43891 -1;38575 -1;4\
    4003 -1;39206 -1;44191 -1;40440 -1;44261 -1;45147 -1;45214 -1;45326 -1;45386 -1;45448 -1;4\
    5538 -1;45541 -1;45617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12701 B14784.155;22797 B14784.188;23750 B14784.157;28402 B14784.189;32804 B14784.159;29021 B14\
    784.231;33249 B14784.161;33270 B14784.191;38773 B14784.163;31454 B14784.192;33613 B14784.165;3\
    8854 B14784.193;39386 B14784.167;39237 B14784.194;40427 B14784.169;44204 B14784.195;44258 B147\
    84.171;38171 B14784.223;43891 B14784.173;38575 B14784.197;44003 B14784.175;39206 B14784.198;44\
    191 B14784.177;40440 B14784.199;44261 B14784.179;45147 B14784.200;45214 B14784.181;45326 B1478\
    4.201;45386 B14784.183;45448 B14784.202;45538 B14784.185;45541 B14784.203;45617 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14960
end
end
end

/- ENReplay.Batches.Degree.B0234 -/
section
/- ENReplay.Batches.Degree.B0234 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1084715) 67108864, degreeTerms% "12696 1;12\
    700 -1;22300 -1;25412 -1;28402 -1;32804 -1;23754 -1;32817 -1;33270 -1;38773 -1;32274 -1;35\
    318 -1;38854 -1;39386 -1;43887 -1;43998 -1;44204 -1;44258 -1;28810 -1;35312 -1;38575 -1;44\
    003 -1;33627 -1;39392 -1;40440 -1;44261 -1;41009 -1;41601 -1;45326 -1;45386 -1;45221 -1;45\
    391 -1;45541 -1;45617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12700 B14976.0;22300 B14976.1;25412 B14976.2;28402 B14976.3;32804 B14976.4;23754 B14976.5;3281\
    7 B14976.6;33270 B14976.7;38773 B14976.8;32274 B14976.9;35318 B14976.10;38854 B14976.11;39386 \
    B14976.12;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.16;28810 B14976.17;3531\
    2 B14976.18;38575 B14976.19;44003 B14976.20;33627 B14976.21;39392 B14976.22;40440 B14976.23;44\
    261 B14976.24;41009 B14976.25;41601 B14976.26;45326 B14976.27;45386 B14976.28;45221 B14976.29;\
    45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-126893) 8388608, degreeTerms% "12696 1;1269\
    9 -1;22769 -1;28377 -1;29021 -1;33249 -1;23754 -1;32817 -1;33270 -1;38773 -1;38160 -1;3855\
    3 -1;39237 -1;40427 -1;43887 -1;43998 -1;44204 -1;44258 -1;31423 -1;38844 -1;39206 -1;4419\
    1 -1;33627 -1;39392 -1;40440 -1;44261 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;4539\
    1 -1;45541 -1;45617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12699 B14976.0;22769 B14976.33;28377 B14976.34;29021 B14976.35;33249 B14976.36;23754 B149\
      76.5;32817 B14976.6;33270 B14976.7;38773 B14976.8;38160 B14976.37;38553 B14976.38;39237 \
      B14976.39;40427 B14976.40;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.1\
      6;31423 B14976.41;38844 B14976.42;39206 B14976.43;44191 B14976.44;33627 B14976.21;39392 \
      B14976.22;40440 B14976.23;44261 B14976.24;45145 B14976.45;45331 B14976.46;45448 B14976.4\
      7;45538 B14976.48;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1137721) 33554432, degreeTerms% "12696 1;12\
    698 -1;26723 -1;28799 -1;31454 -1;33613 -1;32274 -1;35318 -1;38854 -1;39386 -1;38160 -1;38\
    553 -1;39237 -1;40427 -1;43887 -1;43998 -1;44204 -1;44258 -1;38883 -1;41035 -1;45147 -1;45\
    214 -1;41009 -1;41601 -1;45326 -1;45386 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;45\
    391 -1;45541 -1;45617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12698 B14976.0;26723 B14976.49;28799 B14976.50;31454 B14976.51;33613 B14976.52;32274 B14976.9;\
    35318 B14976.10;38854 B14976.11;39386 B14976.12;38160 B14976.37;38553 B14976.38;39237 B14976.3\
    9;40427 B14976.40;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.16;38883 B14976\
    .53;41035 B14976.54;45147 B14976.55;45214 B14976.56;41009 B14976.25;41601 B14976.26;45326 B149\
    76.27;45386 B14976.28;45145 B14976.45;45331 B14976.46;45448 B14976.47;45538 B14976.48;45221 B1\
    4976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3843395) 67108864, degreeTerms% "12696 1;12\
    697 -1;26764 -1;32292 -1;38171 -1;43891 -1;28810 -1;35312 -1;38575 -1;44003 -1;31423 -1;38\
    844 -1;39206 -1;44191 -1;33627 -1;39392 -1;40440 -1;44261 -1;38883 -1;41035 -1;45147 -1;45\
    214 -1;41009 -1;41601 -1;45326 -1;45386 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;45\
    391 -1;45541 -1;45617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12697 B14976.0;26764 B14976.57;32292 B14976.58;38171 B14976.59;43891 B14976.60;28810 B149\
      76.17;35312 B14976.18;38575 B14976.19;44003 B14976.20;31423 B14976.41;38844 B14976.42;39\
      206 B14976.43;44191 B14976.44;33627 B14976.21;39392 B14976.22;40440 B14976.23;44261 B149\
      76.24;38883 B14976.53;41035 B14976.54;45147 B14976.55;45214 B14976.56;41009 B14976.25;41\
      601 B14976.26;45326 B14976.27;45386 B14976.28;45145 B14976.45;45331 B14976.46;45448 B149\
      76.47;45538 B14976.48;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-710163) 67108864, degreeTerms% "12703 1;12709 -\
    1;22297 -1;23751 -1;25415 -1;32806 -1;28373 -1;33247 -1;32826 -1;38775 -1;28800 -1;33614 -1;35\
    322 -1;39390 -1;38550 -1;40425 -1;44000 -1;44259 -1;32294 -1;43898 -1;35333 -1;44010 -1;38841 \
    -1;44188 -1;39402 -1;44269 -1;41039 -1;45216 -1;41628 -1;45388 -1;45337 -1;45539 -1;45397 -1;4\
    5618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12709 B14976.0;22297 B14976.61;23751 B14976.62;25415 B14976.2;32806 B14976.4;28373 B14976\
      .34;33247 B14976.36;32826 B14976.6;38775 B14976.8;28800 B14976.50;33614 B14976.52;35322 \
      B14976.10;39390 B14976.12;38550 B14976.38;40425 B14976.40;44000 B14976.14;44259 B14976.1\
      6;32294 B14976.58;43898 B14976.60;35333 B14976.18;44010 B14976.20;38841 B14976.42;44188 \
      B14976.44;39402 B14976.22;44269 B14976.24;41039 B14976.54;45216 B14976.56;41628 B14976.6\
      3;45388 B14976.28;45337 B14976.46;45539 B14976.48;45397 B14976.30;45618 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1272587) 67108864, degreeTerms% "12703 1;12\
    708 -1;22798 -1;23751 -1;28428 -1;32806 -1;29015 -1;33247 -1;33279 -1;38775 -1;31455 -1;33\
    614 -1;38858 -1;39390 -1;39234 -1;40425 -1;44207 -1;44259 -1;38177 -1;43898 -1;38583 -1;44\
    010 -1;39203 -1;44188 -1;40447 -1;44269 -1;45149 -1;45216 -1;45328 -1;45388 -1;45449 -1;45\
    539 -1;45547 -1;45618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12708 B14976.0;22798 B14976.64;23751 B14976.62;28428 B14976.3;32806 B14976.4;29015 B14976\
      .35;33247 B14976.36;33279 B14976.7;38775 B14976.8;31455 B14976.51;33614 B14976.52;38858 \
      B14976.11;39390 B14976.12;39234 B14976.39;40425 B14976.40;44207 B14976.15;44259 B14976.1\
      6;38177 B14976.59;43898 B14976.60;38583 B14976.19;44010 B14976.20;39203 B14976.43;44188 \
      B14976.44;40447 B14976.23;44269 B14976.24;45149 B14976.55;45216 B14976.56;45328 B14976.2\
      7;45388 B14976.28;45449 B14976.47;45539 B14976.48;45547 B14976.31;45618 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1359427) 67108864, degreeTerms% "12703 1;12\
    707 -1;22312 -1;25415 -1;28428 -1;32806 -1;23761 -1;32826 -1;33279 -1;38775 -1;32314 -1;35\
    322 -1;38858 -1;39390 -1;43888 -1;44000 -1;44207 -1;44259 -1;28836 -1;35333 -1;38583 -1;44\
    010 -1;33636 -1;39402 -1;40447 -1;44269 -1;41054 -1;41628 -1;45328 -1;45388 -1;45248 -1;45\
    397 -1;45547 -1;45618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12707 B14976.0;22312 B14976.1;25415 B14976.2;28428 B14976.3;32806 B14976.4;23761 B14976.5;3282\
    6 B14976.6;33279 B14976.7;38775 B14976.8;32314 B14976.9;35322 B14976.10;38858 B14976.11;39390 \
    B14976.12;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.16;28836 B14976.17;3533\
    3 B14976.18;38583 B14976.19;44010 B14976.20;33636 B14976.21;39402 B14976.22;40447 B14976.23;44\
    269 B14976.24;41054 B14976.25;41628 B14976.63;45328 B14976.27;45388 B14976.28;45248 B14976.29;\
    45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-615087) 67108864, degreeTerms% "12703 1;12706 -\
    1;22765 -1;28373 -1;29015 -1;33247 -1;23761 -1;32826 -1;33279 -1;38775 -1;38147 -1;38550 -1;39\
    234 -1;40425 -1;43888 -1;44000 -1;44207 -1;44259 -1;31420 -1;38841 -1;39203 -1;44188 -1;33636 \
    -1;39402 -1;40447 -1;44269 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45397 -1;45547 -1;4\
    5618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12706 B14976.0;22765 B14976.33;28373 B14976.34;29015 B14976.35;33247 B14976.36;23761 B149\
      76.5;32826 B14976.6;33279 B14976.7;38775 B14976.8;38147 B14976.37;38550 B14976.38;39234 \
      B14976.39;40425 B14976.40;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.1\
      6;31420 B14976.41;38841 B14976.42;39203 B14976.43;44188 B14976.44;33636 B14976.21;39402 \
      B14976.22;40447 B14976.23;44269 B14976.24;45168 B14976.65;45337 B14976.46;45449 B14976.4\
      7;45539 B14976.48;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-829141) 67108864, degreeTerms% "12703 1;12705 -\
    1;26732 -1;28800 -1;31455 -1;33614 -1;32314 -1;35322 -1;38858 -1;39390 -1;38147 -1;38550 -1;39\
    234 -1;40425 -1;43888 -1;44000 -1;44207 -1;44259 -1;38892 -1;41039 -1;45149 -1;45216 -1;41054 \
    -1;41628 -1;45328 -1;45388 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45397 -1;45547 -1;4\
    5618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12705 B14976.0;26732 B14976.49;28800 B14976.50;31455 B14976.51;33614 B14976.52;32314 B14976.9;\
    35322 B14976.10;38858 B14976.11;39390 B14976.12;38147 B14976.37;38550 B14976.38;39234 B14976.3\
    9;40425 B14976.40;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.16;38892 B14976\
    .53;41039 B14976.54;45149 B14976.55;45216 B14976.56;41054 B14976.25;41628 B14976.63;45328 B149\
    76.27;45388 B14976.28;45168 B14976.65;45337 B14976.46;45449 B14976.47;45539 B14976.48;45248 B1\
    4976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1114757) 67108864, degreeTerms% "12703 1;12\
    704 -1;26768 -1;32294 -1;38177 -1;43898 -1;28836 -1;35333 -1;38583 -1;44010 -1;31420 -1;38\
    841 -1;39203 -1;44188 -1;33636 -1;39402 -1;40447 -1;44269 -1;38892 -1;41039 -1;45149 -1;45\
    216 -1;41054 -1;41628 -1;45328 -1;45388 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45\
    397 -1;45547 -1;45618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12704 B14976.0;26768 B14976.57;32294 B14976.58;38177 B14976.59;43898 B14976.60;28836 B149\
      76.17;35333 B14976.18;38583 B14976.19;44010 B14976.20;31420 B14976.41;38841 B14976.42;39\
      203 B14976.43;44188 B14976.44;33636 B14976.21;39402 B14976.22;40447 B14976.23;44269 B149\
      76.24;38892 B14976.53;41039 B14976.54;45149 B14976.55;45216 B14976.56;41054 B14976.25;41\
      628 B14976.63;45328 B14976.27;45388 B14976.28;45168 B14976.65;45337 B14976.46;45449 B149\
      76.47;45539 B14976.48;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1057135) 33554432, degreeTerms% "12710 1;1\
    2716 -1;22298 -1;23752 -1;25416 -1;32816 -1;28397 -1;33269 -1;32846 -1;38784 -1;28805 -1;3\
    3626 -1;35309 -1;39391 -1;38574 -1;40439 -1;44002 -1;44260 -1;32265 -1;43912 -1;35325 -1;4\
    4026 -1;38866 -1;44222 -1;39421 -1;44290 -1;41004 -1;45217 -1;41595 -1;45389 -1;45343 -1;4\
    5540 -1;45403 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12716 B14976.0;22298 B14976.61;23752 B14976.62;25416 B14976.2;32816 B14976.4;28397 B14976\
      .34;33269 B14976.36;32846 B14976.6;38784 B14976.8;28805 B14976.50;33626 B14976.52;35309 \
      B14976.10;39391 B14976.12;38574 B14976.38;40439 B14976.40;44002 B14976.14;44260 B14976.1\
      6;32265 B14976.58;43912 B14976.60;35325 B14976.18;44026 B14976.20;38866 B14976.66;44222 \
      B14976.67;39421 B14976.22;44290 B14976.24;41004 B14976.54;45217 B14976.56;41595 B14976.6\
      3;45389 B14976.28;45343 B14976.46;45540 B14976.48;45403 B14976.30;45619 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-890469) 67108864, degreeTerms% "12710 1;12\
    715 -1;22799 -1;23752 -1;28432 -1;32816 -1;29037 -1;33269 -1;33304 -1;38784 -1;31458 -1;33\
    626 -1;38859 -1;39391 -1;39246 -1;40439 -1;44208 -1;44260 -1;38176 -1;43912 -1;38607 -1;44\
    026 -1;39264 -1;44222 -1;40464 -1;44290 -1;45140 -1;45217 -1;45329 -1;45389 -1;45450 -1;45\
    540 -1;45558 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12715 B14976.0;22799 B14976.64;23752 B14976.62;28432 B14976.3;32816 B14976.4;29037 B14976\
      .68;33269 B14976.36;33304 B14976.7;38784 B14976.8;31458 B14976.51;33626 B14976.52;38859 \
      B14976.11;39391 B14976.12;39246 B14976.39;40439 B14976.40;44208 B14976.15;44260 B14976.1\
      6;38176 B14976.69;43912 B14976.60;38607 B14976.19;44026 B14976.20;39264 B14976.43;44222 \
      B14976.67;40464 B14976.23;44290 B14976.24;45140 B14976.70;45217 B14976.56;45329 B14976.2\
      7;45389 B14976.28;45450 B14976.47;45540 B14976.48;45558 B14976.31;45619 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-190589) 16777216, degreeTerms% "12710 1;12\
    714 -1;22323 -1;25416 -1;28432 -1;32816 -1;23773 -1;32846 -1;33304 -1;38784 -1;32325 -1;35\
    309 -1;38859 -1;39391 -1;43890 -1;44002 -1;44208 -1;44260 -1;28820 -1;35325 -1;38607 -1;44\
    026 -1;33652 -1;39421 -1;40464 -1;44290 -1;41042 -1;41595 -1;45329 -1;45389 -1;45256 -1;45\
    403 -1;45558 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12714 B14976.0;22323 B14976.1;25416 B14976.2;28432 B14976.3;32816 B14976.4;23773 B14976.5;3284\
    6 B14976.6;33304 B14976.7;38784 B14976.8;32325 B14976.9;35309 B14976.10;38859 B14976.11;39391 \
    B14976.12;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.16;28820 B14976.17;3532\
    5 B14976.18;38607 B14976.19;44026 B14976.20;33652 B14976.21;39421 B14976.22;40464 B14976.23;44\
    290 B14976.24;41042 B14976.25;41595 B14976.63;45329 B14976.27;45389 B14976.28;45256 B14976.29;\
    45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-958209) 67108864, degreeTerms% "12710 1;12\
    713 -1;22806 -1;28397 -1;29037 -1;33269 -1;23773 -1;32846 -1;33304 -1;38784 -1;38170 -1;38\
    574 -1;39246 -1;40439 -1;43890 -1;44002 -1;44208 -1;44260 -1;31463 -1;38866 -1;39264 -1;44\
    222 -1;33652 -1;39421 -1;40464 -1;44290 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;45\
    403 -1;45558 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12713 B14976.0;22806 B14976.33;28397 B14976.34;29037 B14976.68;33269 B14976.36;23773 B149\
      76.5;32846 B14976.6;33304 B14976.7;38784 B14976.8;38170 B14976.71;38574 B14976.38;39246 \
      B14976.39;40439 B14976.40;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.1\
      6;31463 B14976.41;38866 B14976.66;39264 B14976.43;44222 B14976.67;33652 B14976.21;39421 \
      B14976.22;40464 B14976.23;44290 B14976.24;45150 B14976.45;45343 B14976.46;45450 B14976.4\
      7;45540 B14976.48;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-472821) 33554432, degreeTerms% "12710 1;12\
    712 -1;26763 -1;28805 -1;31458 -1;33626 -1;32325 -1;35309 -1;38859 -1;39391 -1;38170 -1;38\
    574 -1;39246 -1;40439 -1;43890 -1;44002 -1;44208 -1;44260 -1;38875 -1;41004 -1;45140 -1;45\
    217 -1;41042 -1;41595 -1;45329 -1;45389 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;45\
    403 -1;45558 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12712 B14976.0;26763 B14976.49;28805 B14976.50;31458 B14976.51;33626 B14976.52;32325 B14976.9;\
    35309 B14976.10;38859 B14976.11;39391 B14976.12;38170 B14976.71;38574 B14976.38;39246 B14976.3\
    9;40439 B14976.40;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.16;38875 B14976\
    .72;41004 B14976.54;45140 B14976.70;45217 B14976.56;41042 B14976.25;41595 B14976.63;45329 B149\
    76.27;45389 B14976.28;45150 B14976.45;45343 B14976.46;45450 B14976.47;45540 B14976.48;45256 B1\
    4976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1221383) 67108864, degreeTerms% "12710 1;1\
    2711 -1;26718 -1;32265 -1;38176 -1;43912 -1;28820 -1;35325 -1;38607 -1;44026 -1;31463 -1;3\
    8866 -1;39264 -1;44222 -1;33652 -1;39421 -1;40464 -1;44290 -1;38875 -1;41004 -1;45140 -1;4\
    5217 -1;41042 -1;41595 -1;45329 -1;45389 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;4\
    5403 -1;45558 -1;45619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12711 B14976.0;26718 B14976.57;32265 B14976.58;38176 B14976.69;43912 B14976.60;28820 B149\
      76.17;35325 B14976.18;38607 B14976.19;44026 B14976.20;31463 B14976.41;38866 B14976.66;39\
      264 B14976.43;44222 B14976.67;33652 B14976.21;39421 B14976.22;40464 B14976.23;44290 B149\
      76.24;38875 B14976.72;41004 B14976.54;45140 B14976.70;45217 B14976.56;41042 B14976.25;41\
      595 B14976.63;45329 B14976.27;45389 B14976.28;45150 B14976.45;45343 B14976.46;45450 B149\
      76.47;45540 B14976.48;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-956933) 16777216, degreeTerms% "12717 1;12723 -\
    1;22301 -1;23755 -1;25420 -1;32819 -1;28403 -1;33272 -1;32848 -1;38786 -1;28811 -1;33629 -1;35\
    315 -1;39394 -1;38576 -1;40441 -1;44004 -1;44262 -1;32270 -1;43914 -1;35328 -1;44028 -1;38868 \
    -1;44224 -1;39425 -1;44292 -1;41014 -1;45222 -1;41606 -1;45392 -1;45345 -1;45542 -1;45405 -1;4\
    5620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12723 B14976.0;22301 B14976.61;23755 B14976.62;25420 B14976.2;32819 B14976.4;28403 B14976\
      .34;33272 B14976.36;32848 B14976.6;38786 B14976.8;28811 B14976.50;33629 B14976.52;35315 \
      B14976.10;39394 B14976.12;38576 B14976.38;40441 B14976.40;44004 B14976.14;44262 B14976.1\
      6;32270 B14976.58;43914 B14976.60;35328 B14976.18;44028 B14976.20;38868 B14976.42;44224 \
      B14976.44;39425 B14976.22;44292 B14976.24;41014 B14976.54;45222 B14976.56;41606 B14976.6\
      3;45392 B14976.28;45345 B14976.46;45542 B14976.48;45405 B14976.30;45620 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1151727) 16777216, degreeTerms% "12717 1;12\
    722 -1;22777 -1;23755 -1;28422 -1;32819 -1;29028 -1;33272 -1;33301 -1;38786 -1;31440 -1;33\
    629 -1;38860 -1;39394 -1;39225 -1;40441 -1;44209 -1;44262 -1;38150 -1;43914 -1;38598 -1;44\
    028 -1;39255 -1;44224 -1;40459 -1;44292 -1;45148 -1;45222 -1;45332 -1;45392 -1;45451 -1;45\
    542 -1;45559 -1;45620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12722 B14976.0;22777 B14976.64;23755 B14976.62;28422 B14976.3;32819 B14976.4;29028 B14976\
      .68;33272 B14976.36;33301 B14976.7;38786 B14976.8;31440 B14976.51;33629 B14976.52;38860 \
      B14976.11;39394 B14976.12;39225 B14976.39;40441 B14976.40;44209 B14976.15;44262 B14976.1\
      6;38150 B14976.69;43914 B14976.60;38598 B14976.19;44028 B14976.20;39255 B14976.43;44224 \
      B14976.44;40459 B14976.23;44292 B14976.24;45148 B14976.70;45222 B14976.56;45332 B14976.2\
      7;45392 B14976.28;45451 B14976.47;45542 B14976.48;45559 B14976.31;45620 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1119341) 33554432, degreeTerms% "12717 1;12\
    721 -1;22324 -1;25420 -1;28422 -1;32819 -1;23774 -1;32848 -1;33301 -1;38786 -1;32327 -1;35\
    315 -1;38860 -1;39394 -1;43892 -1;44004 -1;44209 -1;44262 -1;28821 -1;35328 -1;38598 -1;44\
    028 -1;33653 -1;39425 -1;40459 -1;44292 -1;41046 -1;41606 -1;45332 -1;45392 -1;45258 -1;45\
    405 -1;45559 -1;45620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12721 B14976.0;22324 B14976.1;25420 B14976.2;28422 B14976.3;32819 B14976.4;23774 B14976.5;3284\
    8 B14976.6;33301 B14976.7;38786 B14976.8;32327 B14976.9;35315 B14976.10;38860 B14976.11;39394 \
    B14976.12;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.16;28821 B14976.17;3532\
    8 B14976.18;38598 B14976.19;44028 B14976.20;33653 B14976.21;39425 B14976.22;40459 B14976.23;44\
    292 B14976.24;41046 B14976.25;41606 B14976.63;45332 B14976.27;45392 B14976.28;45258 B14976.29;\
    45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1379785) 33554432, degreeTerms% "12717 1;12\
    720 -1;22807 -1;28403 -1;29028 -1;33272 -1;23774 -1;32848 -1;33301 -1;38786 -1;38172 -1;38\
    576 -1;39225 -1;40441 -1;43892 -1;44004 -1;44209 -1;44262 -1;31464 -1;38868 -1;39255 -1;44\
    224 -1;33653 -1;39425 -1;40459 -1;44292 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45\
    405 -1;45559 -1;45620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12720 B14976.0;22807 B14976.33;28403 B14976.34;29028 B14976.68;33272 B14976.36;23774 B149\
      76.5;32848 B14976.6;33301 B14976.7;38786 B14976.8;38172 B14976.71;38576 B14976.38;39225 \
      B14976.39;40441 B14976.40;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.1\
      6;31464 B14976.41;38868 B14976.42;39255 B14976.43;44224 B14976.44;33653 B14976.21;39425 \
      B14976.22;40459 B14976.23;44292 B14976.24;45152 B14976.45;45345 B14976.46;45451 B14976.4\
      7;45542 B14976.48;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1510241) 33554432, degreeTerms% "12717 1;12\
    719 -1;26765 -1;28811 -1;31440 -1;33629 -1;32327 -1;35315 -1;38860 -1;39394 -1;38172 -1;38\
    576 -1;39225 -1;40441 -1;43892 -1;44004 -1;44209 -1;44262 -1;38876 -1;41014 -1;45148 -1;45\
    222 -1;41046 -1;41606 -1;45332 -1;45392 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45\
    405 -1;45559 -1;45620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12719 B14976.0;26765 B14976.49;28811 B14976.50;31440 B14976.51;33629 B14976.52;32327 B14976.9;\
    35315 B14976.10;38860 B14976.11;39394 B14976.12;38172 B14976.71;38576 B14976.38;39225 B14976.3\
    9;40441 B14976.40;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.16;38876 B14976\
    .72;41014 B14976.54;45148 B14976.70;45222 B14976.56;41046 B14976.25;41606 B14976.63;45332 B149\
    76.27;45392 B14976.28;45152 B14976.45;45345 B14976.46;45451 B14976.47;45542 B14976.48;45258 B1\
    4976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1697247) 33554432, degreeTerms% "12717 1;12\
    718 -1;26719 -1;32270 -1;38150 -1;43914 -1;28821 -1;35328 -1;38598 -1;44028 -1;31464 -1;38\
    868 -1;39255 -1;44224 -1;33653 -1;39425 -1;40459 -1;44292 -1;38876 -1;41014 -1;45148 -1;45\
    222 -1;41046 -1;41606 -1;45332 -1;45392 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45\
    405 -1;45559 -1;45620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12718 B14976.0;26719 B14976.57;32270 B14976.58;38150 B14976.69;43914 B14976.60;28821 B149\
      76.17;35328 B14976.18;38598 B14976.19;44028 B14976.20;31464 B14976.41;38868 B14976.42;39\
      255 B14976.43;44224 B14976.44;33653 B14976.21;39425 B14976.22;40459 B14976.23;44292 B149\
      76.24;38876 B14976.72;41014 B14976.54;45148 B14976.70;45222 B14976.56;41046 B14976.25;41\
      606 B14976.63;45332 B14976.27;45392 B14976.28;45152 B14976.45;45345 B14976.46;45451 B149\
      76.47;45542 B14976.48;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-344503) 33554432, degreeTerms% "12724 1;12727 -\
    1;22303 -1;23758 -1;25418 -1;32821 -2;28404 -1;33276 -1;38787 -1;28807 -1;33630 -1;35311 -2;39\
    395 -2;38580 -1;40444 -1;44006 -2;44265 -2;32273 -1;43894 -1;38861 -1;44212 -1;41008 -1;45223 \
    -1;41599 -1;45393 -2;45333 -1;45544 -1;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12727 B14976.73;22303 B14976.61;23758 B14976.62;25418 B14976.2;32821 B14976.4;28404 B14976.34;\
    33276 B14976.36;32821 B14976.6;38787 B14976.8;28807 B14976.50;33630 B14976.52;35311 B14976.10;\
    39395 B14976.12;38580 B14976.38;40444 B14976.40;44006 B14976.14;44265 B14976.16;32273 B14976.5\
    8;43894 B14976.60;35311 B14976.18;44006 B14976.20;38861 B14976.66;44212 B14976.67;39395 B14976\
    .22;44265 B14976.24;41008 B14976.54;45223 B14976.56;41599 B14976.63;45393 B14976.28;45333 B149\
    76.46;45544 B14976.48;45393 B14976.30;45621 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (374035) 67108864, degreeTerms% "12724 1;1272\
    6 -1;22801 -1;23758 -1;28404 -1;32821 -1;29038 -1;33276 -2;38787 -1;31459 -1;33630 -1;3886\
    1 -1;39395 -1;39250 -2;40444 -2;44212 -2;44265 -2;38174 -1;43894 -1;38580 -1;44006 -1;4514\
    2 -1;45223 -1;45333 -1;45393 -1;45452 -1;45544 -2;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12726 B14976.73;22801 B14976.64;23758 B14976.62;28404 B14976.3;32821 B14976.4;29038 B14976.68;\
    33276 B14976.36;33276 B14976.7;38787 B14976.8;31459 B14976.51;33630 B14976.52;38861 B14976.11;\
    39395 B14976.12;39250 B14976.39;40444 B14976.40;44212 B14976.15;44265 B14976.16;38174 B14976.5\
    9;43894 B14976.60;38580 B14976.19;44006 B14976.20;39250 B14976.43;44212 B14976.67;40444 B14976\
    .23;44265 B14976.24;45142 B14976.70;45223 B14976.56;45333 B14976.27;45393 B14976.28;45452 B149\
    76.47;45544 B14976.48;45544 B14976.31;45621 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-344503) 33554432, degreeTerms% "12724 1;12727 -\
    1;22303 -1;25418 -1;28404 -1;32821 -2;23758 -1;33276 -1;38787 -1;32273 -1;35311 -2;38861 -1;39\
    395 -2;43894 -1;44006 -2;44212 -1;44265 -2;28807 -1;38580 -1;33630 -1;40444 -1;41008 -1;41599 \
    -1;45333 -1;45393 -2;45223 -1;45544 -1;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12727 B14976.73;22303 B14976.61;23758 B14976.62;25418 B14976.2;32821 B14976.4;28404 B14976.34;\
    33276 B14976.36;32821 B14976.6;38787 B14976.8;28807 B14976.50;33630 B14976.52;35311 B14976.10;\
    39395 B14976.12;38580 B14976.38;40444 B14976.40;44006 B14976.14;44265 B14976.16;32273 B14976.5\
    8;43894 B14976.60;35311 B14976.18;44006 B14976.20;38861 B14976.66;44212 B14976.67;39395 B14976\
    .22;44265 B14976.24;41008 B14976.54;45223 B14976.56;41599 B14976.63;45393 B14976.28;45333 B149\
    76.46;45544 B14976.48;45393 B14976.30;45621 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (374035) 67108864, degreeTerms% "12724 1;1272\
    6 -1;22801 -1;28404 -1;29038 -1;33276 -2;23758 -1;32821 -1;38787 -1;38174 -1;38580 -1;3925\
    0 -2;40444 -2;43894 -1;44006 -1;44212 -2;44265 -2;31459 -1;38861 -1;33630 -1;39395 -1;4514\
    2 -1;45333 -1;45452 -1;45544 -2;45223 -1;45393 -1;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12726 B14976.73;22801 B14976.64;23758 B14976.62;28404 B14976.3;32821 B14976.4;29038 B14976.68;\
    33276 B14976.36;33276 B14976.7;38787 B14976.8;31459 B14976.51;33630 B14976.52;38861 B14976.11;\
    39395 B14976.12;39250 B14976.39;40444 B14976.40;44212 B14976.15;44265 B14976.16;38174 B14976.5\
    9;43894 B14976.60;38580 B14976.19;44006 B14976.20;39250 B14976.43;44212 B14976.67;40444 B14976\
    .23;44265 B14976.24;45142 B14976.70;45223 B14976.56;45333 B14976.27;45393 B14976.28;45452 B149\
    76.47;45544 B14976.48;45544 B14976.31;45621 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-189185) 67108864, degreeTerms% "12724 1;12725 \
    -1;26724 -1;28807 -1;31459 -1;33630 -1;32273 -1;35311 -1;38861 -1;39395 -1;38174 -1;38580 -1;3\
    9250 -1;40444 -1;43894 -1;44006 -1;44212 -1;44265 -1;38878 -1;41008 -2;45142 -2;45223 -2;4159\
    9 -1;45333 -2;45393 -2;45452 -1;45544 -2;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12725 B14976.73;26724 B14976.49;28807 B14976.50;31459 B14976.51;33630 B14976.52;32273 B14\
      976.9;35311 B14976.10;38861 B14976.11;39395 B14976.12;38174 B14976.71;38580 B14976.38;39\
      250 B14976.39;40444 B14976.40;43894 B14976.13;44006 B14976.14;44212 B14976.15;44265 B149\
      76.16;38878 B14976.53;41008 B14976.54;45142 B14976.70;45223 B14976.56;41008 B14976.25;41\
      599 B14976.63;45333 B14976.27;45393 B14976.28;45142 B14976.45;45333 B14976.46;45452 B149\
      76.47;45544 B14976.48;45223 B14976.29;45393 B14976.30;45544 B14976.31;45621 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-189185) 67108864, degreeTerms% "12724 1;12725 \
    -1;26724 -1;32273 -1;38174 -1;43894 -1;28807 -1;35311 -1;38580 -1;44006 -1;31459 -1;38861 -1;3\
    9250 -1;44212 -1;33630 -1;39395 -1;40444 -1;44265 -1;38878 -1;41008 -2;45142 -2;45223 -2;4159\
    9 -1;45333 -2;45393 -2;45452 -1;45544 -2;45621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12725 B14976.73;26724 B14976.49;28807 B14976.50;31459 B14976.51;33630 B14976.52;32273 B14\
      976.9;35311 B14976.10;38861 B14976.11;39395 B14976.12;38174 B14976.71;38580 B14976.38;39\
      250 B14976.39;40444 B14976.40;43894 B14976.13;44006 B14976.14;44212 B14976.15;44265 B149\
      76.16;38878 B14976.53;41008 B14976.54;45142 B14976.70;45223 B14976.56;41008 B14976.25;41\
      599 B14976.63;45333 B14976.27;45393 B14976.28;45142 B14976.45;45333 B14976.46;45452 B149\
      76.47;45544 B14976.48;45223 B14976.29;45393 B14976.30;45544 B14976.31;45621 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-963479) 67108864, degreeTerms% "12728 1;12\
    734 -1;22304 -1;23759 -1;25421 -1;32823 -1;28400 -1;33274 -1;32839 -1;38789 -1;28808 -1;33\
    631 -1;35314 -1;39399 -1;38577 -1;40442 -1;44008 -1;44266 -1;32275 -1;43905 -1;35329 -1;44\
    017 -1;38861 -1;44212 -1;39416 -1;44279 -1;41012 -1;45225 -1;41604 -1;45395 -1;45341 -1;45\
    545 -1;45401 -1;45622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12734 B14976.0;22304 B14976.61;23759 B14976.62;25421 B14976.2;32823 B14976.4;28400 B14976\
      .34;33274 B14976.36;32839 B14976.6;38789 B14976.8;28808 B14976.50;33631 B14976.52;35314 \
      B14976.10;39399 B14976.12;38577 B14976.38;40442 B14976.40;44008 B14976.14;44266 B14976.1\
      6;32275 B14976.58;43905 B14976.60;35329 B14976.18;44017 B14976.20;38861 B14976.42;44212 \
      B14976.44;39416 B14976.22;44279 B14976.24;41012 B14976.54;45225 B14976.56;41604 B14976.6\
      3;45395 B14976.28;45341 B14976.46;45545 B14976.48;45401 B14976.30;45622 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1147533) 67108864, degreeTerms% "12728 1;1\
    2733 -1;22802 -1;23759 -1;28431 -1;32823 -1;29029 -1;33274 -1;33294 -1;38789 -1;31460 -1;3\
    3631 -1;38865 -1;39399 -1;39247 -1;40442 -1;44215 -1;44266 -1;38179 -1;43905 -1;38593 -1;4\
    4017 -1;39229 -1;44212 -1;40456 -1;44279 -1;45144 -1;45225 -1;45335 -1;45395 -1;45453 -1;4\
    5545 -1;45553 -1;45622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12733 B14976.0;22802 B14976.64;23759 B14976.62;28431 B14976.3;32823 B14976.4;29029 B14976\
      .35;33274 B14976.36;33294 B14976.7;38789 B14976.8;31460 B14976.51;33631 B14976.52;38865 \
      B14976.11;39399 B14976.12;39247 B14976.39;40442 B14976.40;44215 B14976.15;44266 B14976.1\
      6;38179 B14976.69;43905 B14976.60;38593 B14976.19;44017 B14976.20;39229 B14976.43;44212 \
      B14976.44;40456 B14976.23;44279 B14976.24;45144 B14976.70;45225 B14976.56;45335 B14976.2\
      7;45395 B14976.28;45453 B14976.47;45545 B14976.48;45553 B14976.31;45622 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-771733) 67108864, degreeTerms% "12728 1;12\
    732 -1;22318 -1;25421 -1;28431 -1;32823 -1;23768 -1;32839 -1;33294 -1;38789 -1;32313 -1;35\
    314 -1;38865 -1;39399 -1;43895 -1;44008 -1;44215 -1;44266 -1;28824 -1;35329 -1;38593 -1;44\
    017 -1;33648 -1;39416 -1;40456 -1;44279 -1;41048 -1;41604 -1;45335 -1;45395 -1;45253 -1;45\
    401 -1;45553 -1;45622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12732 B14976.0;22318 B14976.1;25421 B14976.2;28431 B14976.3;32823 B14976.4;23768 B14976.5;3283\
    9 B14976.6;33294 B14976.7;38789 B14976.8;32313 B14976.9;35314 B14976.10;38865 B14976.11;39399 \
    B14976.12;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.16;28824 B14976.17;3532\
    9 B14976.18;38593 B14976.19;44017 B14976.20;33648 B14976.21;39416 B14976.22;40456 B14976.23;44\
    279 B14976.24;41048 B14976.25;41604 B14976.63;45335 B14976.27;45395 B14976.28;45253 B14976.29;\
    45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-510409) 33554432, degreeTerms% "12728 1;12\
    731 -1;22779 -1;28400 -1;29029 -1;33274 -1;23768 -1;32839 -1;33294 -1;38789 -1;38154 -1;38\
    577 -1;39247 -1;40442 -1;43895 -1;44008 -1;44215 -1;44266 -1;31441 -1;38861 -1;39229 -1;44\
    212 -1;33648 -1;39416 -1;40456 -1;44279 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45\
    401 -1;45553 -1;45622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12731 B14976.0;22779 B14976.33;28400 B14976.34;29029 B14976.35;33274 B14976.36;23768 B149\
      76.5;32839 B14976.6;33294 B14976.7;38789 B14976.8;38154 B14976.37;38577 B14976.38;39247 \
      B14976.39;40442 B14976.40;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.1\
      6;31441 B14976.41;38861 B14976.42;39229 B14976.43;44212 B14976.44;33648 B14976.21;39416 \
      B14976.22;40456 B14976.23;44279 B14976.24;45156 B14976.45;45341 B14976.46;45453 B14976.4\
      7;45545 B14976.48;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-493487) 33554432, degreeTerms% "12728 1;12730 -\
    1;26733 -1;28808 -1;31460 -1;33631 -1;32313 -1;35314 -1;38865 -1;39399 -1;38154 -1;38577 -1;39\
    247 -1;40442 -1;43895 -1;44008 -1;44215 -1;44266 -1;38879 -1;41012 -1;45144 -1;45225 -1;41048 \
    -1;41604 -1;45335 -1;45395 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45401 -1;45553 -1;4\
    5622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12730 B14976.0;26733 B14976.49;28808 B14976.50;31460 B14976.51;33631 B14976.52;32313 B14976.9;\
    35314 B14976.10;38865 B14976.11;39399 B14976.12;38154 B14976.37;38577 B14976.38;39247 B14976.3\
    9;40442 B14976.40;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.16;38879 B14976\
    .72;41012 B14976.54;45144 B14976.70;45225 B14976.56;41048 B14976.25;41604 B14976.63;45335 B149\
    76.27;45395 B14976.28;45156 B14976.45;45341 B14976.46;45453 B14976.47;45545 B14976.48;45253 B1\
    4976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-461441) 33554432, degreeTerms% "12728 1;12729 -\
    1;26726 -1;32275 -1;38179 -1;43905 -1;28824 -1;35329 -1;38593 -1;44017 -1;31441 -1;38861 -1;39\
    229 -1;44212 -1;33648 -1;39416 -1;40456 -1;44279 -1;38879 -1;41012 -1;45144 -1;45225 -1;41048 \
    -1;41604 -1;45335 -1;45395 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45401 -1;45553 -1;4\
    5622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12729 B14976.0;26726 B14976.57;32275 B14976.58;38179 B14976.69;43905 B14976.60;28824 B149\
      76.17;35329 B14976.18;38593 B14976.19;44017 B14976.20;31441 B14976.41;38861 B14976.42;39\
      229 B14976.43;44212 B14976.44;33648 B14976.21;39416 B14976.22;40456 B14976.23;44279 B149\
      76.24;38879 B14976.72;41012 B14976.54;45144 B14976.70;45225 B14976.56;41048 B14976.25;41\
      604 B14976.63;45335 B14976.27;45395 B14976.28;45156 B14976.45;45341 B14976.46;45453 B149\
      76.47;45545 B14976.48;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-703167) 67108864, degreeTerms% "12735 1;12741 -\
    1;22316 -1;23765 -1;25426 -1;32837 -1;28430 -1;33290 -1;32851 -1;38794 -1;28838 -1;33647 -1;35\
    342 -1;39415 -1;38589 -1;40453 -1;44015 -1;44276 -1;32310 -1;43917 -1;35339 -1;44031 -1;38873 \
    -1;44227 -1;39435 -1;44293 -1;41069 -1;45252 -1;41635 -1;45400 -1;45346 -1;45551 -1;45406 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12741 B14976.0;22316 B14976.61;23765 B14976.62;25426 B14976.2;32837 B14976.4;28430 B14976\
      .34;33290 B14976.36;32851 B14976.6;38794 B14976.8;28838 B14976.50;33647 B14976.52;35342 \
      B14976.10;39415 B14976.12;38589 B14976.38;40453 B14976.40;44015 B14976.14;44276 B14976.1\
      6;32310 B14976.58;43917 B14976.60;35339 B14976.18;44031 B14976.20;38873 B14976.42;44227 \
      B14976.44;39435 B14976.22;44293 B14976.24;41069 B14976.54;45252 B14976.56;41635 B14976.2\
      6;45400 B14976.28;45346 B14976.46;45551 B14976.48;45406 B14976.30;45623 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-621985) 33554432, degreeTerms% "12735 1;12740 -\
    1;22773 -1;23765 -1;28418 -1;32837 -1;29023 -1;33290 -1;33299 -1;38794 -1;31437 -1;33647 -1;38\
    859 -1;39415 -1;39222 -1;40453 -1;44208 -1;44276 -1;38146 -1;43917 -1;38595 -1;44031 -1;39252 \
    -1;44227 -1;40457 -1;44293 -1;45169 -1;45252 -1;45340 -1;45400 -1;45454 -1;45551 -1;45560 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12740 B14976.0;22773 B14976.64;23765 B14976.62;28418 B14976.3;32837 B14976.4;29023 B14976\
      .68;33290 B14976.36;33299 B14976.7;38794 B14976.8;31437 B14976.51;33647 B14976.52;38859 \
      B14976.74;39415 B14976.12;39222 B14976.39;40453 B14976.40;44208 B14976.75;44276 B14976.1\
      6;38146 B14976.69;43917 B14976.60;38595 B14976.19;44031 B14976.20;39252 B14976.43;44227 \
      B14976.44;40457 B14976.23;44293 B14976.24;45169 B14976.55;45252 B14976.56;45340 B14976.2\
      7;45400 B14976.28;45454 B14976.47;45551 B14976.48;45560 B14976.31;45623 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-681747) 67108864, degreeTerms% "12735 1;12739 -\
    1;22325 -1;25426 -1;28418 -1;32837 -1;23775 -1;32851 -1;33299 -1;38794 -1;32330 -1;35342 -1;38\
    859 -1;39415 -1;43903 -1;44015 -1;44208 -1;44276 -1;28826 -1;35339 -1;38595 -1;44031 -1;33656 \
    -1;39435 -1;40457 -1;44293 -1;41064 -1;41635 -1;45340 -1;45400 -1;45261 -1;45406 -1;45560 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12739 B14976.0;22325 B14976.1;25426 B14976.2;28418 B14976.3;32837 B14976.4;23775 B14976.5;3285\
    1 B14976.6;33299 B14976.7;38794 B14976.8;32330 B14976.9;35342 B14976.10;38859 B14976.74;39415 \
    B14976.12;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.16;28826 B14976.17;3533\
    9 B14976.18;38595 B14976.19;44031 B14976.20;33656 B14976.21;39435 B14976.22;40457 B14976.23;44\
    293 B14976.24;41064 B14976.25;41635 B14976.26;45340 B14976.27;45400 B14976.28;45261 B14976.29;\
    45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-981361) 67108864, degreeTerms% "12735 1;12738 -\
    1;22808 -1;28430 -1;29023 -1;33290 -1;23775 -1;32851 -1;33299 -1;38794 -1;38180 -1;38589 -1;39\
    222 -1;40453 -1;43903 -1;44015 -1;44208 -1;44276 -1;31467 -1;38873 -1;39252 -1;44227 -1;33656 \
    -1;39435 -1;40457 -1;44293 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12738 B14976.0;22808 B14976.33;28430 B14976.34;29023 B14976.68;33290 B14976.36;23775 B149\
      76.5;32851 B14976.6;33299 B14976.7;38794 B14976.8;38180 B14976.71;38589 B14976.38;39222 \
      B14976.39;40453 B14976.40;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.1\
      6;31467 B14976.41;38873 B14976.42;39252 B14976.43;44227 B14976.44;33656 B14976.21;39435 \
      B14976.22;40457 B14976.23;44293 B14976.24;45162 B14976.45;45346 B14976.46;45454 B14976.4\
      7;45551 B14976.48;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-176105) 16777216, degreeTerms% "12735 1;12737 -\
    1;26770 -1;28838 -1;31437 -1;33647 -1;32330 -1;35342 -1;38859 -1;39415 -1;38180 -1;38589 -1;39\
    222 -1;40453 -1;43903 -1;44015 -1;44208 -1;44276 -1;38886 -1;41069 -1;45169 -1;45252 -1;41064 \
    -1;41635 -1;45340 -1;45400 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12737 B14976.0;26770 B14976.49;28838 B14976.50;31437 B14976.51;33647 B14976.52;32330 B14976.9;\
    35342 B14976.10;38859 B14976.74;39415 B14976.12;38180 B14976.71;38589 B14976.38;39222 B14976.3\
    9;40453 B14976.40;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.16;38886 B14976\
    .72;41069 B14976.54;45169 B14976.55;45252 B14976.56;41064 B14976.25;41635 B14976.26;45340 B149\
    76.27;45400 B14976.28;45162 B14976.45;45346 B14976.46;45454 B14976.47;45551 B14976.48;45261 B1\
    4976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-135917) 16777216, degreeTerms% "12735 1;12736 -\
    1;26728 -1;32310 -1;38146 -1;43917 -1;28826 -1;35339 -1;38595 -1;44031 -1;31467 -1;38873 -1;39\
    252 -1;44227 -1;33656 -1;39435 -1;40457 -1;44293 -1;38886 -1;41069 -1;45169 -1;45252 -1;41064 \
    -1;41635 -1;45340 -1;45400 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;4\
    5623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12736 B14976.0;26728 B14976.57;32310 B14976.58;38146 B14976.69;43917 B14976.60;28826 B149\
      76.17;35339 B14976.18;38595 B14976.19;44031 B14976.20;31467 B14976.41;38873 B14976.42;39\
      252 B14976.43;44227 B14976.44;33656 B14976.21;39435 B14976.22;40457 B14976.23;44293 B149\
      76.24;38886 B14976.72;41069 B14976.54;45169 B14976.55;45252 B14976.56;41064 B14976.25;41\
      635 B14976.26;45340 B14976.27;45400 B14976.28;45162 B14976.45;45346 B14976.46;45454 B149\
      76.47;45551 B14976.48;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-767169) 33554432, degreeTerms% "12742 1;12745 -\
    1;22319 -1;23769 -1;25427 -1;32841 -2;28421 -1;33292 -1;38795 -1;28829 -1;33649 -1;35341 -2;39\
    420 -2;38590 -1;40454 -1;44019 -2;44280 -2;32315 -1;43906 -1;38864 -1;44214 -1;41066 -1;45255 \
    -1;41636 -1;45402 -2;45342 -1;45554 -1;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12745 B14976.73;22319 B14976.61;23769 B14976.62;25427 B14976.2;32841 B14976.4;28421 B14976.34;\
    33292 B14976.36;32841 B14976.6;38795 B14976.8;28829 B14976.50;33649 B14976.52;35341 B14976.10;\
    39420 B14976.12;38590 B14976.38;40454 B14976.40;44019 B14976.14;44280 B14976.16;32315 B14976.5\
    8;43906 B14976.60;35341 B14976.18;44019 B14976.20;38864 B14976.42;44214 B14976.44;39420 B14976\
    .22;44280 B14976.24;41066 B14976.54;45255 B14976.56;41636 B14976.63;45402 B14976.28;45342 B149\
    76.46;45554 B14976.48;45402 B14976.30;45624 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1382809) 67108864, degreeTerms% "12742 1;12744 \
    -1;22780 -1;23769 -1;28421 -1;32841 -1;29025 -1;33292 -2;38795 -1;31442 -1;33649 -1;38864 -1;3\
    9420 -1;39226 -2;40454 -2;44214 -2;44280 -2;38156 -1;43906 -1;38590 -1;44019 -1;45165 -1;4525\
    5 -1;45342 -1;45402 -1;45455 -1;45554 -2;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12744 B14976.73;22780 B14976.64;23769 B14976.62;28421 B14976.3;32841 B14976.4;29025 B14976.68;\
    33292 B14976.36;33292 B14976.7;38795 B14976.8;31442 B14976.51;33649 B14976.52;38864 B14976.74;\
    39420 B14976.12;39226 B14976.39;40454 B14976.40;44214 B14976.75;44280 B14976.16;38156 B14976.6\
    9;43906 B14976.60;38590 B14976.19;44019 B14976.20;39226 B14976.43;44214 B14976.44;40454 B14976\
    .23;44280 B14976.24;45165 B14976.70;45255 B14976.56;45342 B14976.27;45402 B14976.28;45455 B149\
    76.47;45554 B14976.48;45554 B14976.31;45624 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-767169) 33554432, degreeTerms% "12742 1;12745 \
    -1;22319 -1;25427 -1;28421 -1;32841 -2;23769 -1;33292 -1;38795 -1;32315 -1;35341 -2;38864 -1;3\
    9420 -2;43906 -1;44019 -2;44214 -1;44280 -2;28829 -1;38590 -1;33649 -1;40454 -1;41066 -1;4163\
    6 -1;45342 -1;45402 -2;45255 -1;45554 -1;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12745 B14976.73;22319 B14976.61;23769 B14976.62;25427 B14976.2;32841 B14976.4;28421 B14976.34;\
    33292 B14976.36;32841 B14976.6;38795 B14976.8;28829 B14976.50;33649 B14976.52;35341 B14976.10;\
    39420 B14976.12;38590 B14976.38;40454 B14976.40;44019 B14976.14;44280 B14976.16;32315 B14976.5\
    8;43906 B14976.60;35341 B14976.18;44019 B14976.20;38864 B14976.42;44214 B14976.44;39420 B14976\
    .22;44280 B14976.24;41066 B14976.54;45255 B14976.56;41636 B14976.63;45402 B14976.28;45342 B149\
    76.46;45554 B14976.48;45402 B14976.30;45624 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1382809) 67108864, degreeTerms% "12742 1;1\
    2744 -1;22780 -1;28421 -1;29025 -1;33292 -2;23769 -1;32841 -1;38795 -1;38156 -1;38590 -1;3\
    9226 -2;40454 -2;43906 -1;44019 -1;44214 -2;44280 -2;31442 -1;38864 -1;33649 -1;39420 -1;4\
    5165 -1;45342 -1;45455 -1;45554 -2;45255 -1;45402 -1;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12744 B14976.73;22780 B14976.64;23769 B14976.62;28421 B14976.3;32841 B14976.4;29025 B14976.68;\
    33292 B14976.36;33292 B14976.7;38795 B14976.8;31442 B14976.51;33649 B14976.52;38864 B14976.74;\
    39420 B14976.12;39226 B14976.39;40454 B14976.40;44214 B14976.75;44280 B14976.16;38156 B14976.6\
    9;43906 B14976.60;38590 B14976.19;44019 B14976.20;39226 B14976.43;44214 B14976.44;40454 B14976\
    .23;44280 B14976.24;45165 B14976.70;45255 B14976.56;45342 B14976.27;45402 B14976.28;45455 B149\
    76.47;45554 B14976.48;45554 B14976.31;45624 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-624227) 33554432, degreeTerms% "12742 1;12743 \
    -1;26735 -1;28829 -1;31442 -1;33649 -1;32315 -1;35341 -1;38864 -1;39420 -1;38156 -1;38590 -1;3\
    9226 -1;40454 -1;43906 -1;44019 -1;44214 -1;44280 -1;38888 -1;41066 -2;45165 -2;45255 -2;4163\
    6 -1;45342 -2;45402 -2;45455 -1;45554 -2;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12743 B14976.73;26735 B14976.49;28829 B14976.50;31442 B14976.51;33649 B14976.52;32315 B14\
      976.9;35341 B14976.10;38864 B14976.74;39420 B14976.12;38156 B14976.37;38590 B14976.38;39\
      226 B14976.39;40454 B14976.40;43906 B14976.13;44019 B14976.14;44214 B14976.75;44280 B149\
      76.16;38888 B14976.53;41066 B14976.54;45165 B14976.70;45255 B14976.56;41066 B14976.25;41\
      636 B14976.63;45342 B14976.27;45402 B14976.28;45165 B14976.45;45342 B14976.46;45455 B149\
      76.47;45554 B14976.48;45255 B14976.29;45402 B14976.30;45554 B14976.31;45624 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-624227) 33554432, degreeTerms% "12742 1;12743 \
    -1;26735 -1;32315 -1;38156 -1;43906 -1;28829 -1;35341 -1;38590 -1;44019 -1;31442 -1;38864 -1;3\
    9226 -1;44214 -1;33649 -1;39420 -1;40454 -1;44280 -1;38888 -1;41066 -2;45165 -2;45255 -2;4163\
    6 -1;45342 -2;45402 -2;45455 -1;45554 -2;45624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12743 B14976.73;26735 B14976.49;28829 B14976.50;31442 B14976.51;33649 B14976.52;32315 B14\
      976.9;35341 B14976.10;38864 B14976.74;39420 B14976.12;38156 B14976.37;38590 B14976.38;39\
      226 B14976.39;40454 B14976.40;43906 B14976.13;44019 B14976.14;44214 B14976.75;44280 B149\
      76.16;38888 B14976.53;41066 B14976.54;45165 B14976.70;45255 B14976.56;41066 B14976.25;41\
      636 B14976.63;45342 B14976.27;45402 B14976.28;45165 B14976.45;45342 B14976.46;45455 B149\
      76.47;45554 B14976.48;45255 B14976.29;45402 B14976.30;45554 B14976.31;45624 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-80921) 4194304, degreeTerms% "12746 1;1275\
    2 -1;22326 -1;23776 -1;25428 -1;32852 -1;28478 -1;33374 -1;35194 -1;39436 -1;28488 -1;3338\
    5 -1;35208 -1;39459 -1;38353 -1;39916 -1;44033 -1;44349 -1;31331 -1;44804 -1;32893 -1;4489\
    3 -1;38902 -1;45128 -1;39499 -1;45296 -1;38909 -1;45140 -1;39508 -1;45329 -1;44311 -1;4566\
    2 -1;44396 -1;45713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12752 B14976.76;22326 B14976.77;23776 B14976.78;25428 B14976.79;32852 B14976.80;28478 B14976.8\
    1;33374 B14976.82;35194 B14976.83;39436 B14976.84;28488 B14976.85;33385 B14976.86;35208 B14976\
    .87;39459 B14976.88;38353 B14976.89;39916 B14976.90;44033 B14976.91;44349 B14976.92;31331 B149\
    76.93;44804 B14976.94;32893 B14976.95;44893 B14976.96;38902 B14976.97;45128 B14976.98;39499 B1\
    4976.99;45296 B14976.100;38909 B14976.101;45140 B14976.102;39508 B14976.103;45329 B14976.104;4\
    4311 B14976.105;45662 B14976.106;44396 B14976.107;45713 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-798565) 67108864, degreeTerms% "12746 1;12\
    751 -1;22903 -1;23776 -1;31342 -1;32852 -1;29109 -1;33374 -1;38875 -1;39436 -1;29131 -1;33\
    385 -1;38886 -1;39459 -1;35898 -1;39916 -1;44294 -1;44349 -1;38252 -1;44804 -1;44813 -1;44\
    893 -1;40961 -1;45128 -1;45150 -1;45296 -1;40990 -1;45140 -1;45162 -1;45329 -1;42071 -1;45\
    662 -1;45682 -1;45713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12751 B14976.76;22903 B14976.109;23776 B14976.78;31342 B14976.110;32852 B14976.80;29109 B14976\
    .111;33374 B14976.82;38875 B14976.112;39436 B14976.84;29131 B14976.113;33385 B14976.86;38886 B\
    14976.114;39459 B14976.88;35898 B14976.115;39916 B14976.90;44294 B14976.116;44349 B14976.92;38\
    252 B14976.117;44804 B14976.94;44813 B14976.118;44893 B14976.96;40961 B14976.119;45128 B14976.\
    98;45150 B14976.120;45296 B14976.100;40990 B14976.121;45140 B14976.102;45162 B14976.122;45329 \
    B14976.104;42071 B14976.123;45662 B14976.106;45682 B14976.124;45713 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1094953) 67108864, degreeTerms% "12746 1;12\
    750 -1;22353 -1;25428 -1;31342 -1;32852 -1;28512 -1;35194 -1;38875 -1;39436 -1;28532 -1;35\
    208 -1;38886 -1;39459 -1;38389 -1;44033 -1;44294 -1;44349 -1;23799 -1;32893 -1;44813 -1;44\
    893 -1;33430 -1;39499 -1;45150 -1;45296 -1;33439 -1;39508 -1;45162 -1;45329 -1;39941 -1;44\
    396 -1;45682 -1;45713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12750 B14976.76;22353 B14976.125;25428 B14976.79;31342 B14976.110;32852 B14976.80;28512 B14976\
    .126;35194 B14976.83;38875 B14976.112;39436 B14976.84;28532 B14976.127;35208 B14976.87;38886 B\
    14976.114;39459 B14976.88;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;23\
    799 B14976.129;32893 B14976.95;44813 B14976.118;44893 B14976.96;33430 B14976.130;39499 B14976.\
    99;45150 B14976.120;45296 B14976.100;33439 B14976.131;39508 B14976.103;45162 B14976.122;45329 \
    B14976.104;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1564809) 67108864, degreeTerms% "12746 1;12\
    749 -1;25668 -1;28478 -1;29109 -1;33374 -1;28512 -1;35194 -1;38875 -1;39436 -1;29682 -1;38\
    353 -1;35898 -1;39916 -1;38389 -1;44033 -1;44294 -1;44349 -1;29122 -1;38902 -1;40961 -1;45\
    128 -1;33430 -1;39499 -1;45150 -1;45296 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44\
    396 -1;45682 -1;45713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12749 B14976.76;25668 B14976.133;28478 B14976.81;29109 B14976.111;33374 B14976.82;28512 B14976\
    .126;35194 B14976.83;38875 B14976.112;39436 B14976.84;29682 B14976.134;38353 B14976.89;35898 B\
    14976.115;39916 B14976.90;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;29\
    122 B14976.135;38902 B14976.97;40961 B14976.119;45128 B14976.98;33430 B14976.130;39499 B14976.\
    99;45150 B14976.120;45296 B14976.100;35903 B14976.136;44311 B14976.105;42071 B14976.123;45662 \
    B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-710649) 16777216, degreeTerms% "12746 1;12748 -\
    1;25686 -1;28488 -1;29131 -1;33385 -1;28532 -1;35208 -1;38886 -1;39459 -1;29682 -1;38353 -1;35\
    898 -1;39916 -1;38389 -1;44033 -1;44294 -1;44349 -1;29136 -1;38909 -1;40990 -1;45140 -1;33439 \
    -1;39508 -1;45162 -1;45329 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44396 -1;45682 -1;4\
    5713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12748 B14976.76;25686 B14976.137;28488 B14976.85;29131 B14976.113;33385 B14976.86;28532 B14976\
    .127;35208 B14976.87;38886 B14976.114;39459 B14976.88;29682 B14976.134;38353 B14976.89;35898 B\
    14976.115;39916 B14976.90;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;29\
    136 B14976.138;38909 B14976.101;40990 B14976.121;45140 B14976.102;33439 B14976.131;39508 B1497\
    6.103;45162 B14976.122;45329 B14976.104;35903 B14976.136;44311 B14976.105;42071 B14976.123;456\
    62 B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2836163) 67108864, degreeTerms% "12746 1;12\
    747 -1;22914 -1;31331 -1;38252 -1;44804 -1;23799 -1;32893 -1;44813 -1;44893 -1;29122 -1;38\
    902 -1;40961 -1;45128 -1;33430 -1;39499 -1;45150 -1;45296 -1;29136 -1;38909 -1;40990 -1;45\
    140 -1;33439 -1;39508 -1;45162 -1;45329 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44\
    396 -1;45682 -1;45713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12747 B14976.76;22914 B14976.139;31331 B14976.93;38252 B14976.117;44804 B14976.94;23799 B14976\
    .129;32893 B14976.95;44813 B14976.118;44893 B14976.96;29122 B14976.135;38902 B14976.97;40961 B\
    14976.119;45128 B14976.98;33430 B14976.130;39499 B14976.99;45150 B14976.120;45296 B14976.100;2\
    9136 B14976.138;38909 B14976.101;40990 B14976.121;45140 B14976.102;33439 B14976.131;39508 B149\
    76.103;45162 B14976.122;45329 B14976.104;35903 B14976.136;44311 B14976.105;42071 B14976.123;45\
    662 B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1769735) 33554432, degreeTerms% "12753 1;12758 \
    -1;22327 -1;23777 -1;25429 -1;32853 -1;28479 -2;33375 -2;35196 -2;39438 -2;38354 -1;39917 -1;4\
    4034 -1;44350 -1;31332 -1;44806 -1;32894 -1;44896 -1;38904 -2;45131 -2;39501 -2;45299 -2;4431\
    2 -1;45663 -1;44397 -1;45714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12758 B14976.76;22327 B14976.77;23777 B14976.78;25429 B14976.79;32853 B14976.80;28479 B14976.8\
    1;33375 B14976.82;35196 B14976.83;39438 B14976.84;28479 B14976.85;33375 B14976.86;35196 B14976\
    .87;39438 B14976.88;38354 B14976.89;39917 B14976.90;44034 B14976.91;44350 B14976.92;31332 B149\
    76.93;44806 B14976.94;32894 B14976.95;44896 B14976.96;38904 B14976.97;45131 B14976.98;39501 B1\
    4976.99;45299 B14976.100;38904 B14976.101;45131 B14976.140;39501 B14976.103;45299 B14976.104;4\
    4312 B14976.105;45663 B14976.106;44397 B14976.107;45714 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2993249) 33554432, degreeTerms% "12753 1;12757 \
    -1;22904 -1;23777 -1;31343 -1;32853 -1;29113 -2;33375 -2;38876 -2;39438 -2;35900 -1;39917 -1;4\
    4295 -1;44350 -1;38254 -1;44806 -1;44815 -1;44896 -1;40969 -2;45131 -2;45152 -2;45299 -2;4207\
    3 -1;45663 -1;45683 -1;45714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12757 B14976.76;22904 B14976.109;23777 B14976.78;31343 B14976.110;32853 B14976.80;29113 B14976\
    .111;33375 B14976.82;38876 B14976.112;39438 B14976.84;29113 B14976.113;33375 B14976.86;38876 B\
    14976.114;39438 B14976.88;35900 B14976.115;39917 B14976.90;44295 B14976.116;44350 B14976.92;38\
    254 B14976.117;44806 B14976.94;44815 B14976.118;44896 B14976.96;40969 B14976.119;45131 B14976.\
    98;45152 B14976.120;45299 B14976.100;40969 B14976.121;45131 B14976.140;45152 B14976.122;45299 \
    B14976.104;42073 B14976.123;45663 B14976.106;45683 B14976.124;45714 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1396569) 8388608, degreeTerms% "12753 1;12756 -\
    1;22354 -1;25429 -1;31343 -1;32853 -1;28517 -2;35196 -2;38876 -2;39438 -2;38391 -1;44034 -1;44\
    295 -1;44350 -1;23800 -1;32894 -1;44815 -1;44896 -1;33433 -2;39501 -2;45152 -2;45299 -2;39942 \
    -1;44397 -1;45683 -1;45714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12756 B14976.76;22354 B14976.125;25429 B14976.79;31343 B14976.110;32853 B14976.80;28517 B14976\
    .126;35196 B14976.83;38876 B14976.112;39438 B14976.84;28517 B14976.127;35196 B14976.87;38876 B\
    14976.114;39438 B14976.88;38391 B14976.128;44034 B14976.91;44295 B14976.116;44350 B14976.92;23\
    800 B14976.129;32894 B14976.95;44815 B14976.118;44896 B14976.96;33433 B14976.130;39501 B14976.\
    99;45152 B14976.120;45299 B14976.100;33433 B14976.131;39501 B14976.103;45152 B14976.122;45299 \
    B14976.104;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2225959) 33554432, degreeTerms% "12753 1;12\
    755 -1;25672 -1;28479 -1;29113 -1;33375 -1;28517 -1;35196 -1;38876 -1;39438 -1;29685 -1;38\
    354 -1;35900 -1;39917 -1;38391 -1;44034 -1;44295 -1;44350 -1;29126 -1;38904 -1;40969 -1;45\
    131 -1;33433 -1;39501 -1;45152 -1;45299 -1;35905 -1;44312 -1;42073 -1;45663 -1;39942 -1;44\
    397 -1;45683 -1;45714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12755 B14976.141;25672 B14976.133;28479 B14976.81;29113 B14976.111;33375 B14976.82;28517 B1497\
    6.126;35196 B14976.83;38876 B14976.112;39438 B14976.84;29685 B14976.134;38354 B14976.89;35900 \
    B14976.115;39917 B14976.90;38391 B14976.128;44034 B14976.91;44295 B14976.116;44350 B14976.92;2\
    9126 B14976.135;38904 B14976.97;40969 B14976.119;45131 B14976.98;33433 B14976.130;39501 B14976\
    .99;45152 B14976.120;45299 B14976.100;35905 B14976.136;44312 B14976.105;42073 B14976.123;4566\
    3 B14976.106;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2225959) 33554432, degreeTerms% "12753 1;12\
    755 -1;25672 -1;28479 -1;29113 -1;33375 -1;28517 -1;35196 -1;38876 -1;39438 -1;29685 -1;38\
    354 -1;35900 -1;39917 -1;38391 -1;44034 -1;44295 -1;44350 -1;29126 -1;38904 -1;40969 -1;45\
    131 -1;33433 -1;39501 -1;45152 -1;45299 -1;35905 -1;44312 -1;42073 -1;45663 -1;39942 -1;44\
    397 -1;45683 -1;45714 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6638961) 67108864, degreeTerms% "12753 1;12754 \
    -1;22915 -1;31332 -1;38254 -1;44806 -1;23800 -1;32894 -1;44815 -1;44896 -1;29126 -2;38904 -2;4\
    0969 -2;45131 -2;33433 -2;39501 -2;45152 -2;45299 -2;35905 -1;44312 -1;42073 -1;45663 -1;3994\
    2 -1;44397 -1;45683 -1;45714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12754 B14976.76;22915 B14976.139;31332 B14976.93;38254 B14976.117;44806 B14976.94;23800 B14976\
    .129;32894 B14976.95;44815 B14976.118;44896 B14976.96;29126 B14976.135;38904 B14976.97;40969 B\
    14976.119;45131 B14976.98;33433 B14976.130;39501 B14976.99;45152 B14976.120;45299 B14976.100;2\
    9126 B14976.138;38904 B14976.101;40969 B14976.121;45131 B14976.140;33433 B14976.131;39501 B149\
    76.103;45152 B14976.122;45299 B14976.104;35905 B14976.136;44312 B14976.105;42073 B14976.123;45\
    663 B14976.106;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-287491) 16777216, degreeTerms% "12759 1;12\
    765 -1;22328 -1;23778 -1;25430 -1;32855 -1;28480 -1;33377 -1;35195 -1;39439 -1;28489 -1;33\
    387 -1;35203 -1;39460 -1;38356 -1;39919 -1;44035 -1;44351 -1;31313 -1;44805 -1;32881 -1;44\
    895 -1;38881 -1;45130 -1;39481 -1;45298 -1;38884 -1;45141 -1;39483 -1;45321 -1;44300 -1;45\
    664 -1;44380 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12765 B14976.76;22328 B14976.77;23778 B14976.78;25430 B14976.79;32855 B14976.80;28480 B14\
      976.81;33377 B14976.82;35195 B14976.83;39439 B14976.84;28489 B14976.85;33387 B14976.86;3\
      5203 B14976.87;39460 B14976.88;38356 B14976.89;39919 B14976.90;44035 B14976.91;44351 B14\
      976.92;31313 B14976.93;44805 B14976.142;32881 B14976.95;44895 B14976.96;38881 B14976.143\
      \x3b45130 B14976.98;39481 B14976.99;45298 B14976.100;38884 B14976.144;45141 B14976.102;3\
      9483 B14976.103;45321 B14976.104;44300 B14976.145;45664 B14976.106;44380 B14976.107;4571\
      5 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5599861) 67108864, degreeTerms% "12759 1;1\
    2764 -1;22905 -1;23778 -1;31344 -1;32855 -1;29114 -1;33377 -1;38877 -1;39439 -1;29132 -1;3\
    3387 -1;38887 -1;39460 -1;35902 -1;39919 -1;44296 -1;44351 -1;38244 -1;44805 -1;44814 -1;4\
    4895 -1;40967 -1;45130 -1;45151 -1;45298 -1;40985 -1;45141 -1;45159 -1;45321 -1;42079 -1;4\
    5664 -1;45677 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12764 B14976.76;22905 B14976.109;23778 B14976.78;31344 B14976.110;32855 B14976.80;29114 B14976\
    .111;33377 B14976.82;38877 B14976.112;39439 B14976.84;29132 B14976.113;33387 B14976.86;38887 B\
    14976.114;39460 B14976.88;35902 B14976.115;39919 B14976.90;44296 B14976.116;44351 B14976.92;38\
    244 B14976.146;44805 B14976.142;44814 B14976.118;44895 B14976.96;40967 B14976.119;45130 B14976\
    .98;45151 B14976.120;45298 B14976.100;40985 B14976.147;45141 B14976.102;45159 B14976.122;4532\
    1 B14976.104;42079 B14976.123;45664 B14976.106;45677 B14976.124;45715 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4091881) 67108864, degreeTerms% "12759 1;1\
    2763 -1;22348 -1;25430 -1;31344 -1;32855 -1;28515 -1;35195 -1;38877 -1;39439 -1;28529 -1;3\
    5203 -1;38887 -1;39460 -1;38380 -1;44035 -1;44296 -1;44351 -1;23793 -1;32881 -1;44814 -1;4\
    4895 -1;33415 -1;39481 -1;45151 -1;45298 -1;33418 -1;39483 -1;45159 -1;45321 -1;39908 -1;4\
    4380 -1;45677 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12763 B14976.76;22348 B14976.125;25430 B14976.79;31344 B14976.110;32855 B14976.80;28515 B14976\
    .126;35195 B14976.83;38877 B14976.112;39439 B14976.84;28529 B14976.127;35203 B14976.87;38887 B\
    14976.114;39460 B14976.88;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;23\
    793 B14976.129;32881 B14976.95;44814 B14976.118;44895 B14976.96;33415 B14976.130;39481 B14976.\
    99;45151 B14976.120;45298 B14976.100;33418 B14976.131;39483 B14976.103;45159 B14976.122;45321 \
    B14976.104;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3930569) 67108864, degreeTerms% "12759 1;1\
    2762 -1;25673 -1;28480 -1;29114 -1;33377 -1;28515 -1;35195 -1;38877 -1;39439 -1;29690 -1;3\
    8356 -1;35902 -1;39919 -1;38380 -1;44035 -1;44296 -1;44351 -1;29087 -1;38881 -1;40967 -1;4\
    5130 -1;33415 -1;39481 -1;45151 -1;45298 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;4\
    4380 -1;45677 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12762 B14976.76;25673 B14976.133;28480 B14976.81;29114 B14976.111;33377 B14976.82;28515 B14976\
    .126;35195 B14976.83;38877 B14976.112;39439 B14976.84;29690 B14976.134;38356 B14976.89;35902 B\
    14976.115;39919 B14976.90;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;29\
    087 B14976.135;38881 B14976.143;40967 B14976.119;45130 B14976.98;33415 B14976.130;39481 B14976\
    .99;45151 B14976.120;45298 B14976.100;35891 B14976.136;44300 B14976.145;42079 B14976.123;4566\
    4 B14976.106;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4415399) 67108864, degreeTerms% "12759 1;1\
    2761 -1;25687 -1;28489 -1;29132 -1;33387 -1;28529 -1;35203 -1;38887 -1;39460 -1;29690 -1;3\
    8356 -1;35902 -1;39919 -1;38380 -1;44035 -1;44296 -1;44351 -1;29091 -1;38884 -1;40985 -1;4\
    5141 -1;33418 -1;39483 -1;45159 -1;45321 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;4\
    4380 -1;45677 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12761 B14976.76;25687 B14976.137;28489 B14976.85;29132 B14976.113;33387 B14976.86;28529 B14976\
    .127;35203 B14976.87;38887 B14976.114;39460 B14976.88;29690 B14976.134;38356 B14976.89;35902 B\
    14976.115;39919 B14976.90;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;29\
    091 B14976.138;38884 B14976.144;40985 B14976.147;45141 B14976.102;33418 B14976.131;39483 B1497\
    6.103;45159 B14976.122;45321 B14976.104;35891 B14976.136;44300 B14976.145;42079 B14976.123;456\
    64 B14976.106;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1407253) 33554432, degreeTerms% "12759 1;1\
    2760 -1;22891 -1;31313 -1;38244 -1;44805 -1;23793 -1;32881 -1;44814 -1;44895 -1;29087 -1;3\
    8881 -1;40967 -1;45130 -1;33415 -1;39481 -1;45151 -1;45298 -1;29091 -1;38884 -1;40985 -1;4\
    5141 -1;33418 -1;39483 -1;45159 -1;45321 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;4\
    4380 -1;45677 -1;45715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12760 B14976.76;22891 B14976.139;31313 B14976.93;38244 B14976.146;44805 B14976.142;23793 \
      B14976.129;32881 B14976.95;44814 B14976.118;44895 B14976.96;29087 B14976.135;38881 B1497\
      6.143;40967 B14976.119;45130 B14976.98;33415 B14976.130;39481 B14976.99;45151 B14976.120\
      \x3b45298 B14976.100;29091 B14976.138;38884 B14976.144;40985 B14976.147;45141 B14976.102\
      \x3b33418 B14976.131;39483 B14976.103;45159 B14976.122;45321 B14976.104;35891 B14976.136\
      \x3b44300 B14976.145;42079 B14976.123;45664 B14976.106;39908 B14976.132;44380 B14976.107\
      \x3b45677 B14976.124;45715 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15024
end
end

/- ENReplay.Batches.Degree.B0235 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2726373) 67108864, degreeTerms% "12766 1;12\
    772 -1;22330 -1;23779 -1;25432 -1;32856 -1;28485 -1;33378 -1;35198 -1;39440 -1;28494 -1;33\
    388 -1;35205 -1;39461 -1;38357 -1;39903 -1;44036 -1;44353 -1;31336 -1;44808 -1;32875 -1;44\
    899 -1;38897 -1;45133 -1;39473 -1;45302 -1;38899 -1;45143 -1;39475 -1;45323 -1;44306 -1;45\
    665 -1;44367 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12772 B14976.76;22330 B14976.77;23779 B14976.78;25432 B14976.79;32856 B14976.80;28485 B14976.8\
    1;33378 B14976.82;35198 B14976.83;39440 B14976.84;28494 B14976.85;33388 B14976.86;35205 B14976\
    .148;39461 B14976.88;38357 B14976.89;39903 B14976.90;44036 B14976.91;44353 B14976.92;31336 B14\
    976.93;44808 B14976.94;32875 B14976.95;44899 B14976.96;38897 B14976.97;45133 B14976.98;39473 B\
    14976.99;45302 B14976.100;38899 B14976.101;45143 B14976.102;39475 B14976.103;45323 B14976.149;\
    44306 B14976.105;45665 B14976.106;44367 B14976.107;45716 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2411205) 33554432, degreeTerms% "12766 1;12\
    771 -1;22888 -1;23779 -1;31315 -1;32856 -1;29085 -1;33378 -1;38878 -1;39440 -1;29089 -1;33\
    388 -1;38879 -1;39461 -1;35890 -1;39903 -1;44297 -1;44353 -1;38243 -1;44808 -1;44811 -1;44\
    899 -1;40965 -1;45133 -1;45142 -1;45302 -1;40984 -1;45143 -1;45144 -1;45323 -1;42077 -1;45\
    665 -1;45673 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12771 B14976.76;22888 B14976.109;23779 B14976.78;31315 B14976.110;32856 B14976.80;29085 B14976\
    .111;33378 B14976.82;38878 B14976.112;39440 B14976.84;29089 B14976.113;33388 B14976.86;38879 B\
    14976.150;39461 B14976.88;35890 B14976.115;39903 B14976.90;44297 B14976.116;44353 B14976.92;38\
    243 B14976.117;44808 B14976.94;44811 B14976.151;44899 B14976.96;40965 B14976.119;45133 B14976.\
    98;45142 B14976.120;45302 B14976.100;40984 B14976.121;45143 B14976.102;45144 B14976.122;45323 \
    B14976.149;42077 B14976.123;45665 B14976.106;45673 B14976.124;45716 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6140065) 67108864, degreeTerms% "12766 1;12\
    770 -1;22339 -1;25432 -1;31315 -1;32856 -1;28499 -1;35198 -1;38878 -1;39440 -1;28504 -1;35\
    205 -1;38879 -1;39461 -1;38375 -1;44036 -1;44297 -1;44353 -1;23789 -1;32875 -1;44811 -1;44\
    899 -1;33408 -1;39473 -1;45142 -1;45302 -1;33411 -1;39475 -1;45144 -1;45323 -1;39933 -1;44\
    367 -1;45673 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12770 B14976.76;22339 B14976.125;25432 B14976.79;31315 B14976.110;32856 B14976.80;28499 B14976\
    .126;35198 B14976.83;38878 B14976.112;39440 B14976.84;28504 B14976.127;35205 B14976.148;38879 \
    B14976.150;39461 B14976.88;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;2\
    3789 B14976.129;32875 B14976.95;44811 B14976.151;44899 B14976.96;33408 B14976.130;39473 B14976\
    .99;45142 B14976.120;45302 B14976.100;33411 B14976.131;39475 B14976.103;45144 B14976.122;4532\
    3 B14976.149;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-107399) 1048576, degreeTerms% "12766 1;1276\
    9 -1;25674 -1;28485 -1;29085 -1;33378 -1;28499 -1;35198 -1;38878 -1;39440 -1;29689 -1;3835\
    7 -1;35890 -1;39903 -1;38375 -1;44036 -1;44297 -1;44353 -1;29125 -1;38897 -1;40965 -1;4513\
    3 -1;33408 -1;39473 -1;45142 -1;45302 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;4436\
    7 -1;45673 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12769 B14976.76;25674 B14976.133;28485 B14976.81;29085 B14976.111;33378 B14976.82;28499 B14976\
    .126;35198 B14976.83;38878 B14976.112;39440 B14976.84;29689 B14976.134;38357 B14976.89;35890 B\
    14976.115;39903 B14976.90;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;29\
    125 B14976.135;38897 B14976.97;40965 B14976.119;45133 B14976.98;33408 B14976.130;39473 B14976.\
    99;45142 B14976.120;45302 B14976.100;35907 B14976.136;44306 B14976.105;42077 B14976.123;45665 \
    B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6629043) 67108864, degreeTerms% "12766 1;12\
    768 -1;25688 -1;28494 -1;29089 -1;33388 -1;28504 -1;35205 -1;38879 -1;39461 -1;29689 -1;38\
    357 -1;35890 -1;39903 -1;38375 -1;44036 -1;44297 -1;44353 -1;29135 -1;38899 -1;40984 -1;45\
    143 -1;33411 -1;39475 -1;45144 -1;45323 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;44\
    367 -1;45673 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12768 B14976.76;25688 B14976.137;28494 B14976.85;29089 B14976.113;33388 B14976.86;28504 B14976\
    .127;35205 B14976.148;38879 B14976.150;39461 B14976.88;29689 B14976.134;38357 B14976.89;35890 \
    B14976.115;39903 B14976.90;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;2\
    9135 B14976.138;38899 B14976.101;40984 B14976.121;45143 B14976.102;33411 B14976.131;39475 B149\
    76.103;45144 B14976.122;45323 B14976.149;35907 B14976.136;44306 B14976.105;42077 B14976.123;45\
    665 B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5767347) 67108864, degreeTerms% "12766 1;12\
    767 -1;22911 -1;31336 -1;38243 -1;44808 -1;23789 -1;32875 -1;44811 -1;44899 -1;29125 -1;38\
    897 -1;40965 -1;45133 -1;33408 -1;39473 -1;45142 -1;45302 -1;29135 -1;38899 -1;40984 -1;45\
    143 -1;33411 -1;39475 -1;45144 -1;45323 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;44\
    367 -1;45673 -1;45716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12767 B14976.76;22911 B14976.139;31336 B14976.93;38243 B14976.117;44808 B14976.94;23789 B14976\
    .129;32875 B14976.95;44811 B14976.151;44899 B14976.96;29125 B14976.135;38897 B14976.97;40965 B\
    14976.119;45133 B14976.98;33408 B14976.130;39473 B14976.99;45142 B14976.120;45302 B14976.100;2\
    9135 B14976.138;38899 B14976.101;40984 B14976.121;45143 B14976.102;33411 B14976.131;39475 B149\
    76.103;45144 B14976.122;45323 B14976.149;35907 B14976.136;44306 B14976.105;42077 B14976.123;45\
    665 B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-767369) 67108864, degreeTerms% "12773 1;12779 -\
    1;22331 -1;23780 -1;25436 -1;32858 -1;28486 -1;33380 -1;35201 -1;39442 -1;28495 -1;33390 -1;35\
    214 -1;39463 -1;38358 -1;39910 -1;44037 -1;44354 -1;31320 -1;44811 -1;32890 -1;44904 -1;38897 \
    -1;45139 -1;39494 -1;45308 -1;38900 -1;45144 -1;39496 -1;45335 -1;44306 -1;45666 -1;44385 -1;4\
    5717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12779 B14976.76;22331 B14976.77;23780 B14976.78;25436 B14976.79;32858 B14976.80;28486 B14976.8\
    1;33380 B14976.82;35201 B14976.83;39442 B14976.84;28495 B14976.85;33390 B14976.86;35214 B14976\
    .87;39463 B14976.88;38358 B14976.89;39910 B14976.90;44037 B14976.91;44354 B14976.92;31320 B149\
    76.93;44811 B14976.94;32890 B14976.95;44904 B14976.96;38897 B14976.143;45139 B14976.98;39494 B\
    14976.99;45308 B14976.100;38900 B14976.144;45144 B14976.102;39496 B14976.103;45335 B14976.104;\
    44306 B14976.145;45666 B14976.106;44385 B14976.107;45717 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5855209) 67108864, degreeTerms% "12773 1;12\
    778 -1;22894 -1;23780 -1;31322 -1;32858 -1;29094 -1;33380 -1;38880 -1;39442 -1;29098 -1;33\
    390 -1;38889 -1;39463 -1;35884 -1;39910 -1;44298 -1;44354 -1;38237 -1;44811 -1;44817 -1;44\
    904 -1;40964 -1;45139 -1;45157 -1;45308 -1;40979 -1;45144 -1;45166 -1;45335 -1;42075 -1;45\
    666 -1;45680 -1;45717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12778 B14976.76;22894 B14976.109;23780 B14976.78;31322 B14976.110;32858 B14976.80;29094 B14976\
    .111;33380 B14976.82;38880 B14976.112;39442 B14976.84;29098 B14976.113;33390 B14976.86;38889 B\
    14976.114;39463 B14976.88;35884 B14976.115;39910 B14976.90;44298 B14976.116;44354 B14976.92;38\
    237 B14976.117;44811 B14976.94;44817 B14976.118;44904 B14976.96;40964 B14976.119;45139 B14976.\
    98;45157 B14976.120;45308 B14976.100;40979 B14976.121;45144 B14976.102;45166 B14976.122;45335 \
    B14976.104;42075 B14976.123;45666 B14976.106;45680 B14976.124;45717 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (433245) 33554432, degreeTerms% "12773 1;1277\
    7 -1;22351 -1;25436 -1;31322 -1;32858 -1;28516 -1;35201 -1;38880 -1;39442 -1;28531 -1;3521\
    4 -1;38889 -1;39463 -1;38384 -1;44037 -1;44298 -1;44354 -1;23797 -1;32890 -1;44817 -1;4490\
    4 -1;33426 -1;39494 -1;45157 -1;45308 -1;33429 -1;39496 -1;45166 -1;45335 -1;39915 -1;4438\
    5 -1;45680 -1;45717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12777 B14976.76;22351 B14976.125;25436 B14976.79;31322 B14976.110;32858 B14976.80;28516 B14976\
    .126;35201 B14976.83;38880 B14976.112;39442 B14976.84;28531 B14976.127;35214 B14976.87;38889 B\
    14976.114;39463 B14976.88;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;23\
    797 B14976.129;32890 B14976.95;44817 B14976.118;44904 B14976.96;33426 B14976.130;39494 B14976.\
    99;45157 B14976.120;45308 B14976.100;33429 B14976.131;39496 B14976.103;45166 B14976.122;45335 \
    B14976.104;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7078279) 67108864, degreeTerms% "12773 1;12\
    776 -1;25675 -1;28486 -1;29094 -1;33380 -1;28516 -1;35201 -1;38880 -1;39442 -1;29688 -1;38\
    358 -1;35884 -1;39910 -1;38384 -1;44037 -1;44298 -1;44354 -1;29096 -1;38897 -1;40964 -1;45\
    139 -1;33426 -1;39494 -1;45157 -1;45308 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;44\
    385 -1;45680 -1;45717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12776 B14976.76;25675 B14976.133;28486 B14976.81;29094 B14976.111;33380 B14976.82;28516 B14976\
    .126;35201 B14976.83;38880 B14976.112;39442 B14976.84;29688 B14976.134;38358 B14976.89;35884 B\
    14976.115;39910 B14976.90;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;29\
    096 B14976.135;38897 B14976.143;40964 B14976.119;45139 B14976.98;33426 B14976.130;39494 B14976\
    .99;45157 B14976.120;45308 B14976.100;35885 B14976.136;44306 B14976.145;42075 B14976.123;4566\
    6 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-9560411) 67108864, degreeTerms% "12773 1;1\
    2775 -1;25689 -1;28495 -1;29098 -1;33390 -1;28531 -1;35214 -1;38889 -1;39463 -1;29688 -1;3\
    8358 -1;35884 -1;39910 -1;38384 -1;44037 -1;44298 -1;44354 -1;29100 -1;38900 -1;40979 -1;4\
    5144 -1;33429 -1;39496 -1;45166 -1;45335 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;4\
    4385 -1;45680 -1;45717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12775 B14976.76;25689 B14976.137;28495 B14976.85;29098 B14976.113;33390 B14976.86;28531 B14976\
    .127;35214 B14976.87;38889 B14976.114;39463 B14976.88;29688 B14976.134;38358 B14976.89;35884 B\
    14976.115;39910 B14976.90;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;29\
    100 B14976.138;38900 B14976.144;40979 B14976.121;45144 B14976.102;33429 B14976.131;39496 B1497\
    6.103;45166 B14976.122;45335 B14976.104;35885 B14976.136;44306 B14976.145;42075 B14976.123;456\
    66 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7932611) 67108864, degreeTerms% "12773 1;1\
    2774 -1;22897 -1;31320 -1;38237 -1;44811 -1;23797 -1;32890 -1;44817 -1;44904 -1;29096 -1;3\
    8897 -1;40964 -1;45139 -1;33426 -1;39494 -1;45157 -1;45308 -1;29100 -1;38900 -1;40979 -1;4\
    5144 -1;33429 -1;39496 -1;45166 -1;45335 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;4\
    4385 -1;45680 -1;45717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12774 B14976.76;22897 B14976.139;31320 B14976.93;38237 B14976.117;44811 B14976.94;23797 B14976\
    .129;32890 B14976.95;44817 B14976.118;44904 B14976.96;29096 B14976.135;38897 B14976.143;40964 \
    B14976.119;45139 B14976.98;33426 B14976.130;39494 B14976.99;45157 B14976.120;45308 B14976.100;\
    29100 B14976.138;38900 B14976.144;40979 B14976.121;45144 B14976.102;33429 B14976.131;39496 B14\
    976.103;45166 B14976.122;45335 B14976.104;35885 B14976.136;44306 B14976.145;42075 B14976.123;4\
    5666 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-65693) 2097152, degreeTerms% "12780 1;1278\
    4 -1;22332 -1;23781 -1;25433 -1;32859 -2;28482 -1;33381 -1;35197 -1;39443 -2;28496 -1;3339\
    4 -1;35210 -1;39466 -2;38360 -1;39922 -1;44038 -1;44358 -2;31334 -1;44807 -1;44897 -1;3888\
    1 -1;45132 -1;45300 -1;38892 -1;45149 -1;45330 -1;44300 -1;45667 -1;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12784 B14976.152;22332 B14976.77;23781 B14976.78;25433 B14976.79;32859 B14976.80;28482 B14976.\
    81;33381 B14976.82;35197 B14976.83;39443 B14976.84;28496 B14976.85;33394 B14976.86;35210 B1497\
    6.87;39466 B14976.88;38360 B14976.89;39922 B14976.90;44038 B14976.91;44358 B14976.92;31334 B14\
    976.93;44807 B14976.94;32859 B14976.95;44897 B14976.96;38881 B14976.97;45132 B14976.98;39443 B\
    14976.99;45300 B14976.100;38892 B14976.101;45149 B14976.102;39466 B14976.103;45330 B14976.104;\
    44300 B14976.105;45667 B14976.106;44358 B14976.107;45718 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2397717) 67108864, degreeTerms% "12780 1;1\
    2781 -1;22907 -1;23781 -1;31334 -1;32859 -1;29111 -1;33381 -1;38881 -1;39443 -1;29133 -1;3\
    3394 -1;38892 -1;39466 -1;35899 -1;39922 -1;44300 -1;44358 -1;38253 -1;44807 -2;44897 -1;4\
    0962 -1;45132 -2;45300 -1;40991 -1;45149 -2;45330 -1;42072 -1;45667 -2;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12781 B14976.152;22907 B14976.109;23781 B14976.78;31334 B14976.110;32859 B14976.80;29111 B1497\
    6.111;33381 B14976.82;38881 B14976.112;39443 B14976.84;29133 B14976.113;33394 B14976.86;38892 \
    B14976.114;39466 B14976.88;35899 B14976.115;39922 B14976.90;44300 B14976.116;44358 B14976.92;3\
    8253 B14976.117;44807 B14976.94;44807 B14976.118;44897 B14976.96;40962 B14976.119;45132 B14976\
    .98;45132 B14976.120;45300 B14976.100;40991 B14976.121;45149 B14976.102;45149 B14976.153;4533\
    0 B14976.104;42072 B14976.123;45667 B14976.106;45667 B14976.124;45718 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-65693) 2097152, degreeTerms% "12780 1;1278\
    4 -1;22332 -1;25433 -1;31334 -1;32859 -2;28482 -1;35197 -1;38881 -1;39443 -2;28496 -1;3521\
    0 -1;38892 -1;39466 -2;38360 -1;44038 -1;44300 -1;44358 -2;23781 -1;44807 -1;44897 -1;3338\
    1 -1;45132 -1;45300 -1;33394 -1;45149 -1;45330 -1;39922 -1;45667 -1;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12784 B14976.152;22332 B14976.77;23781 B14976.78;25433 B14976.79;32859 B14976.80;28482 B14976.\
    81;33381 B14976.82;35197 B14976.83;39443 B14976.84;28496 B14976.85;33394 B14976.86;35210 B1497\
    6.87;39466 B14976.88;38360 B14976.89;39922 B14976.90;44038 B14976.91;44358 B14976.92;31334 B14\
    976.93;44807 B14976.94;32859 B14976.95;44897 B14976.96;38881 B14976.97;45132 B14976.98;39443 B\
    14976.99;45300 B14976.100;38892 B14976.101;45149 B14976.102;39466 B14976.103;45330 B14976.104;\
    44300 B14976.105;45667 B14976.106;44358 B14976.107;45718 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-186527) 4194304, degreeTerms% "12780 1;12783 -\
    1;25669 -1;28482 -2;29111 -2;33381 -2;35197 -1;38881 -2;39443 -2;29683 -1;38360 -2;35899 -2;39\
    922 -2;44038 -1;44300 -2;44358 -2;40962 -1;45132 -2;45300 -1;42072 -1;45667 -2;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12783 B14976.76;25669 B14976.133;28482 B14976.81;29111 B14976.111;33381 B14976.82;28482 B14976\
    .126;35197 B14976.83;38881 B14976.112;39443 B14976.84;29683 B14976.134;38360 B14976.89;35899 B\
    14976.115;39922 B14976.90;38360 B14976.128;44038 B14976.91;44300 B14976.116;44358 B14976.92;29\
    111 B14976.135;38881 B14976.97;40962 B14976.119;45132 B14976.98;33381 B14976.130;39443 B14976.\
    99;45132 B14976.120;45300 B14976.100;35899 B14976.136;44300 B14976.105;42072 B14976.123;45667 \
    B14976.106;39922 B14976.132;44358 B14976.107;45667 B14976.124;45718 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows15040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2897327) 67108864, degreeTerms% "12780 1;12782 \
    -1;25690 -1;28496 -2;29133 -2;33394 -2;35210 -1;38892 -2;39466 -2;29683 -1;38360 -2;35899 -2;3\
    9922 -2;44038 -1;44300 -2;44358 -2;40991 -1;45149 -2;45330 -1;42072 -1;45667 -2;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12782 B14976.76;25690 B14976.137;28496 B14976.85;29133 B14976.113;33394 B14976.86;28496 B14976\
    .127;35210 B14976.87;38892 B14976.114;39466 B14976.88;29683 B14976.134;38360 B14976.89;35899 B\
    14976.115;39922 B14976.90;38360 B14976.128;44038 B14976.91;44300 B14976.116;44358 B14976.92;29\
    133 B14976.138;38892 B14976.101;40991 B14976.121;45149 B14976.102;33394 B14976.131;39466 B1497\
    6.103;45149 B14976.153;45330 B14976.104;35899 B14976.136;44300 B14976.105;42072 B14976.123;456\
    67 B14976.106;39922 B14976.132;44358 B14976.107;45667 B14976.124;45718 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2397717) 67108864, degreeTerms% "12780 1;12781 \
    -1;22907 -1;31334 -1;38253 -1;44807 -2;23781 -1;32859 -1;44897 -1;29111 -1;38881 -1;40962 -1;4\
    5132 -2;33381 -1;39443 -1;45300 -1;29133 -1;38892 -1;40991 -1;45149 -2;33394 -1;39466 -1;4533\
    0 -1;35899 -1;44300 -1;42072 -1;45667 -2;39922 -1;44358 -1;45718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12781 B14976.152;22907 B14976.109;23781 B14976.78;31334 B14976.110;32859 B14976.80;29111 B1497\
    6.111;33381 B14976.82;38881 B14976.112;39443 B14976.84;29133 B14976.113;33394 B14976.86;38892 \
    B14976.114;39466 B14976.88;35899 B14976.115;39922 B14976.90;44300 B14976.116;44358 B14976.92;3\
    8253 B14976.117;44807 B14976.94;44807 B14976.118;44897 B14976.96;40962 B14976.119;45132 B14976\
    .98;45132 B14976.120;45300 B14976.100;40991 B14976.121;45149 B14976.102;45149 B14976.153;4533\
    0 B14976.104;42072 B14976.123;45667 B14976.106;45667 B14976.124;45718 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6328227) 67108864, degreeTerms% "12785 1;12788 \
    -1;22333 -1;23782 -1;25434 -1;32860 -2;28487 -1;33384 -1;35199 -2;39445 -2;28491 -1;33391 -1;3\
    9464 -2;38362 -1;39924 -1;44039 -1;44359 -2;31335 -1;44809 -1;44900 -1;38890 -1;45134 -1;4530\
    3 -2;38883 -1;45147 -1;44301 -1;45668 -1;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12788 B14976.154;22333 B14976.77;23782 B14976.78;25434 B14976.79;32860 B14976.80;28487 B14976.\
    81;33384 B14976.82;35199 B14976.83;39445 B14976.84;28491 B14976.85;33391 B14976.86;35199 B1497\
    6.148;39464 B14976.88;38362 B14976.89;39924 B14976.90;44039 B14976.91;44359 B14976.92;31335 B1\
    4976.93;44809 B14976.94;32860 B14976.155;44900 B14976.96;38890 B14976.97;45134 B14976.98;3946\
    4 B14976.99;45303 B14976.100;38883 B14976.101;45147 B14976.102;39445 B14976.103;45303 B14976.1\
    49;44301 B14976.156;45668 B14976.106;44359 B14976.157;45719 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1298801) 8388608, degreeTerms% "12785 1;12786 -\
    1;22908 -1;23782 -1;31335 -1;32860 -1;29115 -1;33384 -1;38883 -1;39445 -1;29124 -1;33391 -1;38\
    890 -1;39464 -1;35901 -1;39924 -1;44301 -1;44359 -1;38255 -1;44809 -2;44900 -1;40970 -2;45134 \
    -2;45147 -2;45303 -2;42074 -1;45668 -2;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12786 B14976.154;22908 B14976.109;23782 B14976.78;31335 B14976.158;32860 B14976.80;29115 B1497\
    6.111;33384 B14976.82;38883 B14976.112;39445 B14976.84;29124 B14976.113;33391 B14976.86;38890 \
    B14976.114;39464 B14976.88;35901 B14976.115;39924 B14976.90;44301 B14976.116;44359 B14976.92;3\
    8255 B14976.117;44809 B14976.94;44809 B14976.159;44900 B14976.96;40970 B14976.119;45134 B14976\
    .98;45147 B14976.160;45303 B14976.100;40970 B14976.147;45147 B14976.102;45134 B14976.122;4530\
    3 B14976.149;42074 B14976.123;45668 B14976.106;45668 B14976.161;45719 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6328227) 67108864, degreeTerms% "12785 1;12788 \
    -1;22333 -1;25434 -1;31335 -1;32860 -2;28491 -1;35199 -2;38883 -1;39445 -2;28487 -1;38890 -1;3\
    9464 -2;38362 -1;44039 -1;44301 -1;44359 -2;23782 -1;44809 -1;44900 -1;33391 -1;45147 -1;4530\
    3 -2;33384 -1;45134 -1;39924 -1;45668 -1;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12788 B14976.154;22333 B14976.77;23782 B14976.78;25434 B14976.79;32860 B14976.80;28487 B14976.\
    81;33384 B14976.82;35199 B14976.83;39445 B14976.84;28491 B14976.85;33391 B14976.86;35199 B1497\
    6.148;39464 B14976.88;38362 B14976.89;39924 B14976.90;44039 B14976.91;44359 B14976.92;31335 B1\
    4976.93;44809 B14976.94;32860 B14976.155;44900 B14976.96;38890 B14976.97;45134 B14976.98;3946\
    4 B14976.99;45303 B14976.100;38883 B14976.101;45147 B14976.102;39445 B14976.103;45303 B14976.1\
    49;44301 B14976.156;45668 B14976.106;44359 B14976.157;45719 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2004129) 67108864, degreeTerms% "12785 1;12787 \
    -1;25676 -1;28487 -1;29115 -1;33384 -1;28491 -1;35199 -1;38883 -1;39445 -1;29686 -1;38362 -2;3\
    5901 -2;39924 -2;44039 -1;44301 -2;44359 -2;29124 -1;38890 -1;40970 -1;45134 -1;33391 -1;3946\
    4 -1;45147 -1;45303 -1;42074 -1;45668 -2;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12787 B14976.154;25676 B14976.133;28487 B14976.81;29115 B14976.111;33384 B14976.82;28491 B1497\
    6.126;35199 B14976.83;38883 B14976.112;39445 B14976.84;29686 B14976.134;38362 B14976.89;35901 \
    B14976.115;39924 B14976.90;38362 B14976.162;44039 B14976.91;44301 B14976.116;44359 B14976.92;2\
    9124 B14976.135;38890 B14976.97;40970 B14976.119;45134 B14976.98;33391 B14976.130;39464 B14976\
    .99;45147 B14976.160;45303 B14976.100;35901 B14976.163;44301 B14976.156;42074 B14976.123;4566\
    8 B14976.106;39924 B14976.164;44359 B14976.157;45668 B14976.161;45719 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2004129) 67108864, degreeTerms% "12785 1;12787 \
    -1;25676 -1;28491 -1;29124 -1;33391 -1;28487 -1;35199 -1;38890 -1;39464 -1;29686 -1;38362 -2;3\
    5901 -2;39924 -2;44039 -1;44301 -2;44359 -2;29115 -1;38883 -1;40970 -1;45147 -1;33384 -1;3944\
    5 -1;45134 -1;45303 -1;42074 -1;45668 -2;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12787 B14976.154;25676 B14976.133;28487 B14976.81;29115 B14976.111;33384 B14976.82;28491 B1497\
    6.126;35199 B14976.83;38883 B14976.112;39445 B14976.84;29686 B14976.134;38362 B14976.89;35901 \
    B14976.115;39924 B14976.90;38362 B14976.162;44039 B14976.91;44301 B14976.116;44359 B14976.92;2\
    9124 B14976.135;38890 B14976.97;40970 B14976.119;45134 B14976.98;33391 B14976.130;39464 B14976\
    .99;45147 B14976.160;45303 B14976.100;35901 B14976.163;44301 B14976.156;42074 B14976.123;4566\
    8 B14976.106;39924 B14976.164;44359 B14976.157;45668 B14976.161;45719 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1298801) 8388608, degreeTerms% "12785 1;12786 -\
    1;22908 -1;31335 -1;38255 -1;44809 -2;23782 -1;32860 -1;44900 -1;29124 -1;38890 -1;40970 -2;45\
    134 -2;33391 -1;39464 -1;45147 -2;45303 -2;29115 -1;38883 -1;33384 -1;39445 -1;35901 -1;44301 \
    -1;42074 -1;45668 -2;39924 -1;44359 -1;45719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12786 B14976.154;22908 B14976.109;23782 B14976.78;31335 B14976.158;32860 B14976.80;29115 B1497\
    6.111;33384 B14976.82;38883 B14976.112;39445 B14976.84;29124 B14976.113;33391 B14976.86;38890 \
    B14976.114;39464 B14976.88;35901 B14976.115;39924 B14976.90;44301 B14976.116;44359 B14976.92;3\
    8255 B14976.117;44809 B14976.94;44809 B14976.159;44900 B14976.96;40970 B14976.119;45134 B14976\
    .98;45147 B14976.160;45303 B14976.100;40970 B14976.147;45147 B14976.102;45134 B14976.122;4530\
    3 B14976.149;42074 B14976.123;45668 B14976.106;45668 B14976.161;45719 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-416495) 33554432, degreeTerms% "12789 1;12795 -\
    1;22334 -1;23783 -1;25437 -1;32862 -1;28483 -1;33382 -1;35200 -1;39447 -1;28492 -1;33392 -1;35\
    212 -1;39468 -1;38359 -1;39920 -1;44040 -1;44360 -1;31337 -1;44810 -1;32896 -1;44901 -1;38903 \
    -1;45136 -1;39503 -1;45305 -1;38907 -1;45148 -1;39510 -1;45332 -1;44309 -1;45669 -1;44398 -1;4\
    5720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12795 B14976.76;22334 B14976.77;23783 B14976.78;25437 B14976.79;32862 B14976.80;28483 B14976.8\
    1;33382 B14976.82;35200 B14976.83;39447 B14976.84;28492 B14976.85;33392 B14976.86;35212 B14976\
    .87;39468 B14976.88;38359 B14976.89;39920 B14976.90;44040 B14976.91;44360 B14976.92;31337 B149\
    76.93;44810 B14976.94;32896 B14976.95;44901 B14976.96;38903 B14976.143;45136 B14976.98;39503 B\
    14976.99;45305 B14976.100;38907 B14976.144;45148 B14976.102;39510 B14976.103;45332 B14976.104;\
    44309 B14976.145;45669 B14976.106;44398 B14976.107;45720 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-51117) 8388608, degreeTerms% "12789 1;1279\
    4 -1;22906 -1;23783 -1;31345 -1;32862 -1;29110 -1;33382 -1;38885 -1;39447 -1;29119 -1;3339\
    2 -1;38894 -1;39468 -1;35895 -1;39920 -1;44302 -1;44360 -1;38251 -1;44810 -1;44816 -1;4490\
    1 -1;40955 -1;45136 -1;45154 -1;45305 -1;40960 -1;45148 -1;45164 -1;45332 -1;42060 -1;4566\
    9 -1;45684 -1;45720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12794 B14976.76;22906 B14976.109;23783 B14976.78;31345 B14976.110;32862 B14976.80;29110 B14976\
    .111;33382 B14976.82;38885 B14976.112;39447 B14976.84;29119 B14976.113;33392 B14976.86;38894 B\
    14976.114;39468 B14976.88;35895 B14976.115;39920 B14976.90;44302 B14976.116;44360 B14976.92;38\
    251 B14976.117;44810 B14976.94;44816 B14976.118;44901 B14976.96;40955 B14976.119;45136 B14976.\
    98;45154 B14976.120;45305 B14976.100;40960 B14976.121;45148 B14976.102;45164 B14976.122;45332 \
    B14976.104;42060 B14976.123;45669 B14976.106;45684 B14976.124;45720 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-295897) 16777216, degreeTerms% "12789 1;12\
    793 -1;22355 -1;25437 -1;31345 -1;32862 -1;28513 -1;35200 -1;38885 -1;39447 -1;28522 -1;35\
    212 -1;38894 -1;39468 -1;38387 -1;44040 -1;44302 -1;44360 -1;23801 -1;32896 -1;44816 -1;44\
    901 -1;33431 -1;39503 -1;45154 -1;45305 -1;33436 -1;39510 -1;45164 -1;45332 -1;39936 -1;44\
    398 -1;45684 -1;45720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12793 B14976.76;22355 B14976.125;25437 B14976.79;31345 B14976.110;32862 B14976.80;28513 B14976\
    .126;35200 B14976.83;38885 B14976.112;39447 B14976.84;28522 B14976.127;35212 B14976.87;38894 B\
    14976.114;39468 B14976.88;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;23\
    801 B14976.129;32896 B14976.95;44816 B14976.118;44901 B14976.96;33431 B14976.130;39503 B14976.\
    99;45154 B14976.120;45305 B14976.100;33436 B14976.131;39510 B14976.103;45164 B14976.122;45332 \
    B14976.104;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1202183) 67108864, degreeTerms% "12789 1;1\
    2792 -1;25670 -1;28483 -1;29110 -1;33382 -1;28513 -1;35200 -1;38885 -1;39447 -1;29678 -1;3\
    8359 -1;35895 -1;39920 -1;38387 -1;44040 -1;44302 -1;44360 -1;29117 -1;38903 -1;40955 -1;4\
    5136 -1;33431 -1;39503 -1;45154 -1;45305 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;4\
    4398 -1;45684 -1;45720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12792 B14976.76;25670 B14976.133;28483 B14976.81;29110 B14976.111;33382 B14976.82;28513 B14976\
    .126;35200 B14976.83;38885 B14976.112;39447 B14976.84;29678 B14976.134;38359 B14976.89;35895 B\
    14976.115;39920 B14976.90;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;29\
    117 B14976.135;38903 B14976.143;40955 B14976.119;45136 B14976.98;33431 B14976.130;39503 B14976\
    .99;45154 B14976.120;45305 B14976.100;35896 B14976.136;44309 B14976.145;42060 B14976.123;4566\
    9 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1112331) 67108864, degreeTerms% "12789 1;1\
    2791 -1;25679 -1;28492 -1;29119 -1;33392 -1;28522 -1;35212 -1;38894 -1;39468 -1;29678 -1;3\
    8359 -1;35895 -1;39920 -1;38387 -1;44040 -1;44302 -1;44360 -1;29121 -1;38907 -1;40960 -1;4\
    5148 -1;33436 -1;39510 -1;45164 -1;45332 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;4\
    4398 -1;45684 -1;45720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12791 B14976.76;25679 B14976.137;28492 B14976.85;29119 B14976.113;33392 B14976.86;28522 B14976\
    .127;35212 B14976.87;38894 B14976.114;39468 B14976.88;29678 B14976.134;38359 B14976.89;35895 B\
    14976.115;39920 B14976.90;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;29\
    121 B14976.138;38907 B14976.144;40960 B14976.121;45148 B14976.102;33436 B14976.131;39510 B1497\
    6.103;45164 B14976.122;45332 B14976.104;35896 B14976.136;44309 B14976.145;42060 B14976.123;456\
    69 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-549941) 33554432, degreeTerms% "12789 1;12\
    790 -1;22913 -1;31337 -1;38251 -1;44810 -1;23801 -1;32896 -1;44816 -1;44901 -1;29117 -1;38\
    903 -1;40955 -1;45136 -1;33431 -1;39503 -1;45154 -1;45305 -1;29121 -1;38907 -1;40960 -1;45\
    148 -1;33436 -1;39510 -1;45164 -1;45332 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;44\
    398 -1;45684 -1;45720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12790 B14976.76;22913 B14976.139;31337 B14976.93;38251 B14976.117;44810 B14976.94;23801 B14976\
    .129;32896 B14976.95;44816 B14976.118;44901 B14976.96;29117 B14976.135;38903 B14976.143;40955 \
    B14976.119;45136 B14976.98;33431 B14976.130;39503 B14976.99;45154 B14976.120;45305 B14976.100;\
    29121 B14976.138;38907 B14976.144;40960 B14976.121;45148 B14976.102;33436 B14976.131;39510 B14\
    976.103;45164 B14976.122;45332 B14976.104;35896 B14976.136;44309 B14976.145;42060 B14976.123;4\
    5669 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-352877) 8388608, degreeTerms% "12796 1;12801 -\
    1;22335 -1;23784 -1;25438 -1;32871 -1;28497 -2;33404 -2;35202 -2;39469 -2;38371 -1;39930 -1;44\
    042 -1;44361 -1;31310 -1;44804 -1;32878 -1;44913 -1;38875 -2;45140 -2;39478 -2;45320 -2;44294 \
    -1;45670 -1;44376 -1;45721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12801 B14976.76;22335 B14976.77;23784 B14976.78;25438 B14976.79;32871 B14976.80;28497 B14\
      976.81;33404 B14976.82;35202 B14976.83;39469 B14976.84;28497 B14976.85;33404 B14976.86;3\
      5202 B14976.87;39469 B14976.88;38371 B14976.89;39930 B14976.90;44042 B14976.91;44361 B14\
      976.92;31310 B14976.93;44804 B14976.142;32878 B14976.95;44913 B14976.96;38875 B14976.143\
      \x3b45140 B14976.98;39478 B14976.99;45320 B14976.100;38875 B14976.144;45140 B14976.140;3\
      9478 B14976.103;45320 B14976.104;44294 B14976.145;45670 B14976.106;44376 B14976.107;4572\
      1 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-44383) 524288, degreeTerms% "12796 1;1280\
    0 -1;22909 -1;23784 -1;31346 -1;32871 -1;29134 -2;33404 -2;38895 -2;39469 -2;35908 -1;3993\
    0 -1;44303 -1;44361 -1;38238 -1;44804 -1;44819 -1;44913 -1;40980 -2;45140 -2;45158 -2;4532\
    0 -2;42087 -1;45670 -1;45675 -1;45721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12800 B14976.76;22909 B14976.109;23784 B14976.78;31346 B14976.110;32871 B14976.80;29134 B14976\
    .111;33404 B14976.82;38895 B14976.112;39469 B14976.84;29134 B14976.113;33404 B14976.86;38895 B\
    14976.114;39469 B14976.88;35908 B14976.115;39930 B14976.90;44303 B14976.116;44361 B14976.92;38\
    238 B14976.146;44804 B14976.142;44819 B14976.118;44913 B14976.96;40980 B14976.165;45140 B14976\
    .98;45158 B14976.120;45320 B14976.100;40980 B14976.147;45140 B14976.140;45158 B14976.122;4532\
    0 B14976.104;42087 B14976.166;45670 B14976.106;45675 B14976.124;45721 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1109559) 67108864, degreeTerms% "12796 1;12799 \
    -1;22346 -1;25438 -1;31346 -1;32871 -1;28527 -2;35202 -2;38895 -2;39469 -2;38377 -1;44042 -1;4\
    4303 -1;44361 -1;23791 -1;32878 -1;44819 -1;44913 -1;33412 -2;39478 -2;45158 -2;45320 -2;3990\
    1 -1;44376 -1;45675 -1;45721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12799 B14976.76;22346 B14976.125;25438 B14976.79;31346 B14976.110;32871 B14976.80;28527 B14976\
    .126;35202 B14976.83;38895 B14976.112;39469 B14976.84;28527 B14976.127;35202 B14976.87;38895 B\
    14976.114;39469 B14976.88;38377 B14976.128;44042 B14976.91;44303 B14976.116;44361 B14976.92;23\
    791 B14976.129;32878 B14976.95;44819 B14976.118;44913 B14976.96;33412 B14976.130;39478 B14976.\
    99;45158 B14976.120;45320 B14976.100;33412 B14976.131;39478 B14976.103;45158 B14976.122;45320 \
    B14976.104;39901 B14976.132;44376 B14976.107;45675 B14976.124;45721 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1438757) 33554432, degreeTerms% "12796 1;12\
    798 -1;25691 -1;28497 -1;29134 -1;33404 -1;28527 -1;35202 -1;38895 -1;39469 -1;29697 -1;38\
    371 -1;35908 -1;39930 -1;38377 -1;44042 -1;44303 -1;44361 -1;29082 -1;38875 -1;40980 -1;45\
    140 -1;33412 -1;39478 -1;45158 -1;45320 -1;35887 -1;44294 -1;42087 -1;45670 -1;39901 -1;44\
    376 -1;45675 -1;45721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12798 B14976.141;25691 B14976.133;28497 B14976.81;29134 B14976.111;33404 B14976.82;28527 B1497\
    6.126;35202 B14976.83;38895 B14976.112;39469 B14976.84;29697 B14976.167;38371 B14976.89;35908 \
    B14976.115;39930 B14976.90;38377 B14976.128;44042 B14976.91;44303 B14976.116;44361 B14976.92;2\
    9082 B14976.135;38875 B14976.143;40980 B14976.165;45140 B14976.98;33412 B14976.130;39478 B1497\
    6.99;45158 B14976.120;45320 B14976.100;35887 B14976.136;44294 B14976.145;42087 B14976.166;4567\
    0 B14976.106;39901 B14976.132;44376 B14976.107;45675 B14976.124;45721 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1438757) 33554432, degreeTerms% "12796 1;12\
    798 -1;25691 -1;28497 -1;29134 -1;33404 -1;28527 -1;35202 -1;38895 -1;39469 -1;29697 -1;38\
    371 -1;35908 -1;39930 -1;38377 -1;44042 -1;44303 -1;44361 -1;29082 -1;38875 -1;40980 -1;45\
    140 -1;33412 -1;39478 -1;45158 -1;45320 -1;35887 -1;44294 -1;42087 -1;45670 -1;39901 -1;44\
    376 -1;45675 -1;45721 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2299201) 67108864, degreeTerms% "12796 1;12797 \
    -1;22885 -1;31310 -1;38238 -1;44804 -1;23791 -1;32878 -1;44819 -1;44913 -1;29082 -2;38875 -2;4\
    0980 -2;45140 -2;33412 -2;39478 -2;45158 -2;45320 -2;35887 -1;44294 -1;42087 -1;45670 -1;3990\
    1 -1;44376 -1;45675 -1;45721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12797 B14976.76;22885 B14976.139;31310 B14976.93;38238 B14976.146;44804 B14976.142;23791 \
      B14976.129;32878 B14976.95;44819 B14976.118;44913 B14976.96;29082 B14976.135;38875 B1497\
      6.143;40980 B14976.165;45140 B14976.98;33412 B14976.130;39478 B14976.99;45158 B14976.120\
      \x3b45320 B14976.100;29082 B14976.138;38875 B14976.144;40980 B14976.147;45140 B14976.140\
      \x3b33412 B14976.131;39478 B14976.103;45158 B14976.122;45320 B14976.104;35887 B14976.136\
      \x3b44294 B14976.145;42087 B14976.166;45670 B14976.106;39901 B14976.132;44376 B14976.107\
      \x3b45675 B14976.124;45721 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1272001) 33554432, degreeTerms% "12802 1;12805 \
    -1;22337 -1;23786 -1;25440 -1;32872 -2;28502 -2;33405 -2;35204 -2;39470 -4;38372 -1;39905 -1;4\
    4043 -1;44363 -2;31316 -1;44808 -1;44914 -1;38880 -2;45143 -2;45322 -2;44298 -1;45671 -1;4572\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12805 B14976.152;22337 B14976.77;23786 B14976.78;25440 B14976.79;32872 B14976.80;28502 B14976.\
    81;33405 B14976.82;35204 B14976.83;39470 B14976.84;28502 B14976.85;33405 B14976.86;35204 B1497\
    6.87;39470 B14976.88;38372 B14976.89;39905 B14976.90;44043 B14976.91;44363 B14976.92;31316 B14\
    976.93;44808 B14976.142;32872 B14976.95;44914 B14976.96;38880 B14976.143;45143 B14976.98;3947\
    0 B14976.99;45322 B14976.100;38880 B14976.144;45143 B14976.140;39470 B14976.103;45322 B14976.1\
    04;44298 B14976.145;45671 B14976.106;44363 B14976.107;45722 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-17383) 67108864, degreeTerms% "12802 1;1280\
    3 -1;22889 -1;23786 -1;31316 -1;32872 -1;29090 -2;33405 -2;38880 -2;39470 -2;35893 -1;3990\
    5 -1;44298 -1;44363 -1;38240 -1;44808 -2;44914 -1;40982 -2;45143 -4;45322 -2;42088 -1;4567\
    1 -2;45722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12803 B14976.152;22889 B14976.109;23786 B14976.78;31316 B14976.110;32872 B14976.80;29090 B1497\
    6.111;33405 B14976.82;38880 B14976.168;39470 B14976.84;29090 B14976.113;33405 B14976.86;38880 \
    B14976.150;39470 B14976.88;35893 B14976.115;39905 B14976.90;44298 B14976.169;44363 B14976.92;3\
    8240 B14976.117;44808 B14976.142;44808 B14976.151;44914 B14976.96;40982 B14976.119;45143 B1497\
    6.98;45143 B14976.120;45322 B14976.100;40982 B14976.121;45143 B14976.140;45143 B14976.122;4532\
    2 B14976.104;42088 B14976.123;45671 B14976.106;45671 B14976.124;45722 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1272001) 33554432, degreeTerms% "12802 1;12805 \
    -1;22337 -1;25440 -1;31316 -1;32872 -2;28502 -2;35204 -2;38880 -2;39470 -4;38372 -1;44043 -1;4\
    4298 -1;44363 -2;23786 -1;44808 -1;44914 -1;33405 -2;45143 -2;45322 -2;39905 -1;45671 -1;4572\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12805 B14976.152;22337 B14976.77;23786 B14976.78;25440 B14976.79;32872 B14976.80;28502 B14976.\
    81;33405 B14976.82;35204 B14976.83;39470 B14976.84;28502 B14976.85;33405 B14976.86;35204 B1497\
    6.87;39470 B14976.88;38372 B14976.89;39905 B14976.90;44043 B14976.91;44363 B14976.92;31316 B14\
    976.93;44808 B14976.142;32872 B14976.95;44914 B14976.96;38880 B14976.143;45143 B14976.98;3947\
    0 B14976.99;45322 B14976.100;38880 B14976.144;45143 B14976.140;39470 B14976.103;45322 B14976.1\
    04;44298 B14976.145;45671 B14976.106;44363 B14976.107;45722 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4083709) 67108864, degreeTerms% "12802 1;12804 \
    -1;25692 -1;28502 -2;29090 -2;33405 -2;35204 -1;38880 -2;39470 -2;29698 -1;38372 -2;35893 -2;3\
    9905 -2;44043 -1;44298 -2;44363 -2;40982 -1;45143 -2;45322 -1;42088 -1;45671 -2;45722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12804 B14976.141;25692 B14976.133;28502 B14976.81;29090 B14976.111;33405 B14976.82;28502 B1497\
    6.126;35204 B14976.83;38880 B14976.168;39470 B14976.84;29698 B14976.134;38372 B14976.89;35893 \
    B14976.115;39905 B14976.90;38372 B14976.128;44043 B14976.91;44298 B14976.169;44363 B14976.92;2\
    9090 B14976.135;38880 B14976.143;40982 B14976.119;45143 B14976.98;33405 B14976.130;39470 B1497\
    6.99;45143 B14976.120;45322 B14976.100;35893 B14976.136;44298 B14976.145;42088 B14976.123;4567\
    1 B14976.106;39905 B14976.132;44363 B14976.107;45671 B14976.124;45722 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4083709) 67108864, degreeTerms% "12802 1;12804 \
    -1;25692 -1;28502 -2;29090 -2;33405 -2;35204 -1;38880 -2;39470 -2;29698 -1;38372 -2;35893 -2;3\
    9905 -2;44043 -1;44298 -2;44363 -2;40982 -1;45143 -2;45322 -1;42088 -1;45671 -2;45722 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-17383) 67108864, degreeTerms% "12802 1;1280\
    3 -1;22889 -1;31316 -1;38240 -1;44808 -2;23786 -1;32872 -1;44914 -1;29090 -2;38880 -2;4098\
    2 -2;45143 -4;33405 -2;39470 -2;45322 -2;35893 -1;44298 -1;42088 -1;45671 -2;39905 -1;4436\
    3 -1;45722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12803 B14976.152;22889 B14976.109;23786 B14976.78;31316 B14976.110;32872 B14976.80;29090 B1497\
    6.111;33405 B14976.82;38880 B14976.168;39470 B14976.84;29090 B14976.113;33405 B14976.86;38880 \
    B14976.150;39470 B14976.88;35893 B14976.115;39905 B14976.90;44298 B14976.169;44363 B14976.92;3\
    8240 B14976.117;44808 B14976.142;44808 B14976.151;44914 B14976.96;40982 B14976.119;45143 B1497\
    6.98;45143 B14976.120;45322 B14976.100;40982 B14976.121;45143 B14976.140;45143 B14976.122;4532\
    2 B14976.104;42088 B14976.123;45671 B14976.106;45671 B14976.124;45722 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4785) 33554432, degreeTerms% "12806 1;1281\
    1 -1;22338 -1;23787 -1;25442 -1;32874 -1;28503 -2;33407 -2;35207 -2;39472 -2;38373 -1;3991\
    2 -1;44044 -1;44364 -1;31311 -1;44807 -1;32880 -1;44918 -1;38877 -2;45149 -2;39480 -2;4532\
    8 -2;44296 -1;45672 -1;44377 -1;45723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12811 B14976.76;22338 B14976.77;23787 B14976.78;25442 B14976.79;32874 B14976.80;28503 B14\
      976.81;33407 B14976.82;35207 B14976.83;39472 B14976.84;28503 B14976.85;33407 B14976.86;3\
      5207 B14976.87;39472 B14976.88;38373 B14976.89;39912 B14976.90;44044 B14976.91;44364 B14\
      976.92;31311 B14976.93;44807 B14976.142;32880 B14976.95;44918 B14976.96;38877 B14976.143\
      \x3b45149 B14976.98;39480 B14976.99;45328 B14976.100;38877 B14976.144;45149 B14976.140;3\
      9480 B14976.103;45328 B14976.104;44296 B14976.145;45672 B14976.106;44377 B14976.107;4572\
      3 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-816839) 16777216, degreeTerms% "12806 1;12810 \
    -1;22895 -1;23787 -1;31323 -1;32874 -1;29099 -2;33407 -2;38896 -2;39472 -2;35886 -1;39912 -1;4\
    4304 -1;44364 -1;38234 -1;44807 -1;44814 -1;44918 -1;40977 -2;45149 -2;45159 -2;45328 -2;4208\
    2 -1;45672 -1;45676 -1;45723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12810 B14976.76;22895 B14976.109;23787 B14976.78;31323 B14976.110;32874 B14976.80;29099 B14976\
    .111;33407 B14976.82;38896 B14976.112;39472 B14976.84;29099 B14976.113;33407 B14976.86;38896 B\
    14976.114;39472 B14976.88;35886 B14976.115;39912 B14976.90;44304 B14976.116;44364 B14976.92;38\
    234 B14976.146;44807 B14976.142;44814 B14976.151;44918 B14976.96;40977 B14976.165;45149 B14976\
    .98;45159 B14976.160;45328 B14976.100;40977 B14976.147;45149 B14976.140;45159 B14976.153;4532\
    8 B14976.104;42082 B14976.166;45672 B14976.106;45676 B14976.124;45723 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-694533) 16777216, degreeTerms% "12806 1;12809 \
    -1;22347 -1;25442 -1;31323 -1;32874 -1;28528 -2;35207 -2;38896 -2;39472 -2;38378 -1;44044 -1;4\
    4304 -1;44364 -1;23792 -1;32880 -1;44814 -1;44918 -1;33414 -2;39480 -2;45159 -2;45328 -2;3990\
    2 -1;44377 -1;45676 -1;45723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12809 B14976.76;22347 B14976.125;25442 B14976.79;31323 B14976.110;32874 B14976.80;28528 B14976\
    .126;35207 B14976.83;38896 B14976.112;39472 B14976.84;28528 B14976.127;35207 B14976.87;38896 B\
    14976.114;39472 B14976.88;38378 B14976.128;44044 B14976.91;44304 B14976.116;44364 B14976.92;23\
    792 B14976.129;32880 B14976.95;44814 B14976.151;44918 B14976.96;33414 B14976.130;39480 B14976.\
    99;45159 B14976.160;45328 B14976.100;33414 B14976.131;39480 B14976.103;45159 B14976.153;45328 \
    B14976.104;39902 B14976.132;44377 B14976.107;45676 B14976.124;45723 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5562333) 67108864, degreeTerms% "12806 1;1\
    2808 -1;25693 -1;28503 -1;29099 -1;33407 -1;28528 -1;35207 -1;38896 -1;39472 -1;29696 -1;3\
    8373 -1;35886 -1;39912 -1;38378 -1;44044 -1;44304 -1;44364 -1;29083 -1;38877 -1;40977 -1;4\
    5149 -1;33414 -1;39480 -1;45159 -1;45328 -1;35882 -1;44296 -1;42082 -1;45672 -1;39902 -1;4\
    4377 -1;45676 -1;45723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12808 B14976.141;25693 B14976.133;28503 B14976.81;29099 B14976.111;33407 B14976.82;28528 B1497\
    6.126;35207 B14976.83;38896 B14976.112;39472 B14976.84;29696 B14976.167;38373 B14976.89;35886 \
    B14976.115;39912 B14976.90;38378 B14976.128;44044 B14976.91;44304 B14976.116;44364 B14976.92;2\
    9083 B14976.135;38877 B14976.143;40977 B14976.165;45149 B14976.98;33414 B14976.130;39480 B1497\
    6.99;45159 B14976.160;45328 B14976.100;35882 B14976.136;44296 B14976.145;42082 B14976.166;4567\
    2 B14976.106;39902 B14976.132;44377 B14976.107;45676 B14976.124;45723 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5562333) 67108864, degreeTerms% "12806 1;1\
    2808 -1;25693 -1;28503 -1;29099 -1;33407 -1;28528 -1;35207 -1;38896 -1;39472 -1;29696 -1;3\
    8373 -1;35886 -1;39912 -1;38378 -1;44044 -1;44304 -1;44364 -1;29083 -1;38877 -1;40977 -1;4\
    5149 -1;33414 -1;39480 -1;45159 -1;45328 -1;35882 -1;44296 -1;42082 -1;45672 -1;39902 -1;4\
    4377 -1;45676 -1;45723 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1759609) 67108864, degreeTerms% "12806 1;1\
    2807 -1;22886 -1;31311 -1;38234 -1;44807 -1;23792 -1;32880 -1;44814 -1;44918 -1;29083 -2;3\
    8877 -2;40977 -2;45149 -2;33414 -2;39480 -2;45159 -2;45328 -2;35882 -1;44296 -1;42082 -1;4\
    5672 -1;39902 -1;44377 -1;45676 -1;45723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12807 B14976.76;22886 B14976.139;31311 B14976.93;38234 B14976.146;44807 B14976.142;23792 \
      B14976.129;32880 B14976.95;44814 B14976.151;44918 B14976.96;29083 B14976.135;38877 B1497\
      6.143;40977 B14976.165;45149 B14976.98;33414 B14976.130;39480 B14976.99;45159 B14976.160\
      \x3b45328 B14976.100;29083 B14976.138;38877 B14976.144;40977 B14976.147;45149 B14976.140\
      \x3b33414 B14976.131;39480 B14976.103;45159 B14976.153;45328 B14976.104;35882 B14976.136\
      \x3b44296 B14976.145;42082 B14976.166;45672 B14976.106;39902 B14976.132;44377 B14976.107\
      \x3b45676 B14976.124;45723 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-135455) 8388608, degreeTerms% "12812 1;1281\
    7 -1;22340 -1;23790 -1;25443 -1;32877 -1;28500 -2;33409 -2;35206 -2;39477 -2;38374 -1;3993\
    1 -1;44045 -1;44368 -1;31317 -1;44812 -1;32883 -1;44915 -1;38882 -2;45146 -2;39485 -2;4532\
    5 -2;44299 -1;45674 -1;44381 -1;45724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12817 B14976.76;22340 B14976.77;23790 B14976.78;25443 B14976.79;32877 B14976.80;28500 B14\
      976.81;33409 B14976.82;35206 B14976.83;39477 B14976.84;28500 B14976.85;33409 B14976.86;3\
      5206 B14976.87;39477 B14976.88;38374 B14976.89;39931 B14976.90;44045 B14976.91;44368 B14\
      976.92;31317 B14976.93;44812 B14976.142;32883 B14976.95;44915 B14976.96;38882 B14976.143\
      \x3b45146 B14976.98;39485 B14976.99;45325 B14976.100;38882 B14976.144;45146 B14976.140;3\
      9485 B14976.103;45325 B14976.104;44299 B14976.145;45674 B14976.106;44381 B14976.107;4572\
      4 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-120627) 33554432, degreeTerms% "12812 1;12816 -\
    1;22910 -1;23790 -1;31347 -1;32877 -1;29120 -2;33409 -2;38901 -2;39477 -2;35897 -1;39931 -1;44\
    307 -1;44368 -1;38242 -1;44812 -1;44820 -1;44915 -1;40958 -2;45146 -2;45161 -2;45325 -2;42063 \
    -1;45674 -1;45678 -1;45724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12816 B14976.76;22910 B14976.109;23790 B14976.78;31347 B14976.110;32877 B14976.80;29120 B14976\
    .111;33409 B14976.82;38901 B14976.112;39477 B14976.84;29120 B14976.113;33409 B14976.86;38901 B\
    14976.114;39477 B14976.88;35897 B14976.115;39931 B14976.90;44307 B14976.116;44368 B14976.92;38\
    242 B14976.146;44812 B14976.142;44820 B14976.118;44915 B14976.96;40958 B14976.165;45146 B14976\
    .98;45161 B14976.120;45325 B14976.100;40958 B14976.147;45146 B14976.140;45161 B14976.122;4532\
    5 B14976.104;42063 B14976.166;45674 B14976.106;45678 B14976.124;45724 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1718767) 67108864, degreeTerms% "12812 1;12815 \
    -1;22349 -1;25443 -1;31347 -1;32877 -1;28520 -2;35206 -2;38901 -2;39477 -2;38379 -1;44045 -1;4\
    4307 -1;44368 -1;23794 -1;32883 -1;44820 -1;44915 -1;33416 -2;39485 -2;45161 -2;45325 -2;3990\
    6 -1;44381 -1;45678 -1;45724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12815 B14976.76;22349 B14976.125;25443 B14976.79;31347 B14976.110;32877 B14976.80;28520 B14976\
    .126;35206 B14976.83;38901 B14976.112;39477 B14976.84;28520 B14976.127;35206 B14976.87;38901 B\
    14976.114;39477 B14976.88;38379 B14976.128;44045 B14976.91;44307 B14976.116;44368 B14976.92;23\
    794 B14976.129;32883 B14976.95;44820 B14976.118;44915 B14976.96;33416 B14976.130;39485 B14976.\
    99;45161 B14976.120;45325 B14976.100;33416 B14976.131;39485 B14976.103;45161 B14976.122;45325 \
    B14976.104;39906 B14976.132;44381 B14976.107;45678 B14976.124;45724 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1671905) 67108864, degreeTerms% "12812 1;12\
    814 -1;25680 -1;28500 -1;29120 -1;33409 -1;28520 -1;35206 -1;38901 -1;39477 -1;29681 -1;38\
    374 -1;35897 -1;39931 -1;38379 -1;44045 -1;44307 -1;44368 -1;29086 -1;38882 -1;40958 -1;45\
    146 -1;33416 -1;39485 -1;45161 -1;45325 -1;35889 -1;44299 -1;42063 -1;45674 -1;39906 -1;44\
    381 -1;45678 -1;45724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12814 B14976.141;25680 B14976.133;28500 B14976.81;29120 B14976.111;33409 B14976.82;28520 B1497\
    6.126;35206 B14976.83;38901 B14976.112;39477 B14976.84;29681 B14976.167;38374 B14976.89;35897 \
    B14976.115;39931 B14976.90;38379 B14976.128;44045 B14976.91;44307 B14976.116;44368 B14976.92;2\
    9086 B14976.135;38882 B14976.143;40958 B14976.165;45146 B14976.98;33416 B14976.130;39485 B1497\
    6.99;45161 B14976.120;45325 B14976.100;35889 B14976.136;44299 B14976.145;42063 B14976.166;4567\
    4 B14976.106;39906 B14976.132;44381 B14976.107;45678 B14976.124;45724 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1671905) 67108864, degreeTerms% "12812 1;12\
    814 -1;25680 -1;28500 -1;29120 -1;33409 -1;28520 -1;35206 -1;38901 -1;39477 -1;29681 -1;38\
    374 -1;35897 -1;39931 -1;38379 -1;44045 -1;44307 -1;44368 -1;29086 -1;38882 -1;40958 -1;45\
    146 -1;33416 -1;39485 -1;45161 -1;45325 -1;35889 -1;44299 -1;42063 -1;45674 -1;39906 -1;44\
    381 -1;45678 -1;45724 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-116241) 8388608, degreeTerms% "12812 1;1281\
    3 -1;22890 -1;31317 -1;38242 -1;44812 -1;23794 -1;32883 -1;44820 -1;44915 -1;29086 -2;3888\
    2 -2;40958 -2;45146 -2;33416 -2;39485 -2;45161 -2;45325 -2;35889 -1;44299 -1;42063 -1;4567\
    4 -1;39906 -1;44381 -1;45678 -1;45724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12813 B14976.76;22890 B14976.139;31317 B14976.93;38242 B14976.146;44812 B14976.142;23794 \
      B14976.129;32883 B14976.95;44820 B14976.118;44915 B14976.96;29086 B14976.135;38882 B1497\
      6.143;40958 B14976.165;45146 B14976.98;33416 B14976.130;39485 B14976.99;45161 B14976.120\
      \x3b45325 B14976.100;29086 B14976.138;38882 B14976.144;40958 B14976.147;45146 B14976.140\
      \x3b33416 B14976.131;39485 B14976.103;45161 B14976.122;45325 B14976.104;35889 B14976.136\
      \x3b44299 B14976.145;42063 B14976.166;45674 B14976.106;39906 B14976.132;44381 B14976.107\
      \x3b45678 B14976.124;45724 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-258413) 16777216, degreeTerms% "12818 1;12821 -\
    1;22350 -1;23795 -1;25448 -1;32889 -2;28530 -2;33425 -2;35218 -2;39493 -4;38382 -1;39909 -1;44\
    046 -1;44382 -2;31318 -1;44813 -1;44925 -1;38895 -2;45162 -2;45346 -2;44303 -1;45679 -1;45725 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12821 B14976.152;22350 B14976.77;23795 B14976.78;25448 B14976.79;32889 B14976.80;28530 B14976.\
    81;33425 B14976.82;35218 B14976.83;39493 B14976.84;28530 B14976.85;33425 B14976.86;35218 B1497\
    6.87;39493 B14976.88;38382 B14976.89;39909 B14976.90;44046 B14976.91;44382 B14976.92;31318 B14\
    976.93;44813 B14976.142;32889 B14976.95;44925 B14976.96;38895 B14976.143;45162 B14976.170;3949\
    3 B14976.99;45346 B14976.100;38895 B14976.144;45162 B14976.102;39493 B14976.103;45346 B14976.1\
    04;44303 B14976.145;45679 B14976.106;44382 B14976.107;45725 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2370421) 33554432, degreeTerms% "12818 1;12819 \
    -1;22892 -1;23795 -1;31318 -1;32889 -1;29092 -2;33425 -2;38895 -2;39493 -2;35881 -1;39909 -1;4\
    4303 -1;44382 -1;38233 -1;44813 -2;44925 -1;40976 -2;45162 -4;45346 -2;42080 -1;45679 -2;4572\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12819 B14976.152;22892 B14976.109;23795 B14976.78;31318 B14976.110;32889 B14976.80;29092 B1497\
    6.111;33425 B14976.82;38895 B14976.168;39493 B14976.84;29092 B14976.113;33425 B14976.86;38895 \
    B14976.150;39493 B14976.88;35881 B14976.115;39909 B14976.90;44303 B14976.169;44382 B14976.92;3\
    8233 B14976.117;44813 B14976.142;44813 B14976.151;44925 B14976.96;40976 B14976.119;45162 B1497\
    6.170;45162 B14976.160;45346 B14976.100;40976 B14976.121;45162 B14976.102;45162 B14976.153;453\
    46 B14976.104;42080 B14976.123;45679 B14976.106;45679 B14976.124;45725 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-258413) 16777216, degreeTerms% "12818 1;12821 -\
    1;22350 -1;25448 -1;31318 -1;32889 -2;28530 -2;35218 -2;38895 -2;39493 -4;38382 -1;44046 -1;44\
    303 -1;44382 -2;23795 -1;44813 -1;44925 -1;33425 -2;45162 -2;45346 -2;39909 -1;45679 -1;45725 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12821 B14976.152;22350 B14976.77;23795 B14976.78;25448 B14976.79;32889 B14976.80;28530 B14976.\
    81;33425 B14976.82;35218 B14976.83;39493 B14976.84;28530 B14976.85;33425 B14976.86;35218 B1497\
    6.87;39493 B14976.88;38382 B14976.89;39909 B14976.90;44046 B14976.91;44382 B14976.92;31318 B14\
    976.93;44813 B14976.142;32889 B14976.95;44925 B14976.96;38895 B14976.143;45162 B14976.170;3949\
    3 B14976.99;45346 B14976.100;38895 B14976.144;45162 B14976.102;39493 B14976.103;45346 B14976.1\
    04;44303 B14976.145;45679 B14976.106;44382 B14976.107;45725 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-15917) 4194304, degreeTerms% "12818 1;12820 -1;\
    25694 -1;28530 -2;29092 -2;33425 -2;35218 -1;38895 -2;39493 -2;29695 -1;38382 -2;35881 -2;3990\
    9 -2;44046 -1;44303 -2;44382 -2;40976 -1;45162 -2;45346 -1;42080 -1;45679 -2;45725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12820 B14976.141;25694 B14976.133;28530 B14976.81;29092 B14976.111;33425 B14976.82;28530 B1497\
    6.126;35218 B14976.83;38895 B14976.168;39493 B14976.84;29695 B14976.134;38382 B14976.89;35881 \
    B14976.115;39909 B14976.90;38382 B14976.128;44046 B14976.91;44303 B14976.169;44382 B14976.92;2\
    9092 B14976.135;38895 B14976.143;40976 B14976.119;45162 B14976.170;33425 B14976.130;39493 B149\
    76.99;45162 B14976.160;45346 B14976.100;35881 B14976.136;44303 B14976.145;42080 B14976.123;456\
    79 B14976.106;39909 B14976.132;44382 B14976.107;45679 B14976.124;45725 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-15917) 4194304, degreeTerms% "12818 1;1282\
    0 -1;25694 -1;28530 -2;29092 -2;33425 -2;35218 -1;38895 -2;39493 -2;29695 -1;38382 -2;3588\
    1 -2;39909 -2;44046 -1;44303 -2;44382 -2;40976 -1;45162 -2;45346 -1;42080 -1;45679 -2;4572\
    5 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2370421) 33554432, degreeTerms% "12818 1;1\
    2819 -1;22892 -1;31318 -1;38233 -1;44813 -2;23795 -1;32889 -1;44925 -1;29092 -2;38895 -2;4\
    0976 -2;45162 -4;33425 -2;39493 -2;45346 -2;35881 -1;44303 -1;42080 -1;45679 -2;39909 -1;4\
    4382 -1;45725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12819 B14976.152;22892 B14976.109;23795 B14976.78;31318 B14976.110;32889 B14976.80;29092 B1497\
    6.111;33425 B14976.82;38895 B14976.168;39493 B14976.84;29092 B14976.113;33425 B14976.86;38895 \
    B14976.150;39493 B14976.88;35881 B14976.115;39909 B14976.90;44303 B14976.169;44382 B14976.92;3\
    8233 B14976.117;44813 B14976.142;44813 B14976.151;44925 B14976.96;40976 B14976.119;45162 B1497\
    6.170;45162 B14976.160;45346 B14976.100;40976 B14976.121;45162 B14976.102;45162 B14976.153;453\
    46 B14976.104;42080 B14976.123;45679 B14976.106;45679 B14976.124;45725 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-579903) 67108864, degreeTerms% "12822 1;12825 \
    -1;22352 -1;23798 -1;25449 -1;32892 -2;28521 -2;33427 -2;35217 -2;39498 -4;38383 -1;39913 -1;4\
    4047 -1;44386 -2;31324 -1;44818 -1;44921 -1;38898 -2;45165 -2;45342 -2;44305 -1;45681 -1;4572\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12825 B14976.152;22352 B14976.77;23798 B14976.78;25449 B14976.79;32892 B14976.80;28521 B14976.\
    81;33427 B14976.82;35217 B14976.83;39498 B14976.84;28521 B14976.85;33427 B14976.86;35217 B1497\
    6.87;39498 B14976.88;38383 B14976.89;39913 B14976.90;44047 B14976.91;44386 B14976.92;31324 B14\
    976.93;44818 B14976.142;32892 B14976.95;44921 B14976.96;38898 B14976.143;45165 B14976.170;3949\
    8 B14976.99;45342 B14976.100;38898 B14976.144;45165 B14976.102;39498 B14976.103;45342 B14976.1\
    04;44305 B14976.145;45681 B14976.106;44386 B14976.107;45726 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-464967) 67108864, degreeTerms% "12822 1;12823 \
    -1;22896 -1;23798 -1;31324 -1;32892 -1;29095 -2;33427 -2;38898 -2;39498 -2;35883 -1;39913 -1;4\
    4305 -1;44386 -1;38236 -1;44818 -2;44921 -1;40957 -2;45165 -4;45342 -2;42061 -1;45681 -2;4572\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12823 B14976.152;22896 B14976.109;23798 B14976.78;31324 B14976.110;32892 B14976.80;29095 B1497\
    6.111;33427 B14976.82;38898 B14976.168;39498 B14976.84;29095 B14976.113;33427 B14976.86;38898 \
    B14976.150;39498 B14976.88;35883 B14976.115;39913 B14976.90;44305 B14976.169;44386 B14976.92;3\
    8236 B14976.117;44818 B14976.142;44818 B14976.151;44921 B14976.96;40957 B14976.119;45165 B1497\
    6.170;45165 B14976.160;45342 B14976.100;40957 B14976.121;45165 B14976.102;45165 B14976.153;453\
    42 B14976.104;42061 B14976.123;45681 B14976.106;45681 B14976.124;45726 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-579903) 67108864, degreeTerms% "12822 1;12825 \
    -1;22352 -1;25449 -1;31324 -1;32892 -2;28521 -2;35217 -2;38898 -2;39498 -4;38383 -1;44047 -1;4\
    4305 -1;44386 -2;23798 -1;44818 -1;44921 -1;33427 -2;45165 -2;45342 -2;39913 -1;45681 -1;4572\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12825 B14976.152;22352 B14976.77;23798 B14976.78;25449 B14976.79;32892 B14976.80;28521 B14976.\
    81;33427 B14976.82;35217 B14976.83;39498 B14976.84;28521 B14976.85;33427 B14976.86;35217 B1497\
    6.87;39498 B14976.88;38383 B14976.89;39913 B14976.90;44047 B14976.91;44386 B14976.92;31324 B14\
    976.93;44818 B14976.142;32892 B14976.95;44921 B14976.96;38898 B14976.143;45165 B14976.170;3949\
    8 B14976.99;45342 B14976.100;38898 B14976.144;45165 B14976.102;39498 B14976.103;45342 B14976.1\
    04;44305 B14976.145;45681 B14976.106;44386 B14976.107;45726 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-945911) 33554432, degreeTerms% "12822 1;12824 \
    -1;25681 -1;28521 -2;29095 -2;33427 -2;35217 -1;38898 -2;39498 -2;29680 -1;38383 -2;35883 -2;3\
    9913 -2;44047 -1;44305 -2;44386 -2;40957 -1;45165 -2;45342 -1;42061 -1;45681 -2;45726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12824 B14976.141;25681 B14976.133;28521 B14976.81;29095 B14976.111;33427 B14976.82;28521 B1497\
    6.126;35217 B14976.83;38898 B14976.168;39498 B14976.84;29680 B14976.134;38383 B14976.89;35883 \
    B14976.115;39913 B14976.90;38383 B14976.128;44047 B14976.91;44305 B14976.169;44386 B14976.92;2\
    9095 B14976.135;38898 B14976.143;40957 B14976.119;45165 B14976.170;33427 B14976.130;39498 B149\
    76.99;45165 B14976.160;45342 B14976.100;35883 B14976.136;44305 B14976.145;42061 B14976.123;456\
    81 B14976.106;39913 B14976.132;44386 B14976.107;45681 B14976.124;45726 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows15088
end
end
end
