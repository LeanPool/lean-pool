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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows16704
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064

public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P077

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0264 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (128945) 8388608, degreeTerms% "14649 1;1465\
    0 -1;26312 -1;29999 -1;33367 -1;36251 -1;37230 -1;41186 -1;41236 -1;42454 -1;30022 -1;3627\
    6 -1;41263 -1;42478 -1;41254 -1;45781 -1;46388 -1;46609 -1;33373 -1;41243 -2;45126 -1;4580\
    0 -2;46364 -1;46629 -1;36281 -1;42501 -2;45809 -1;46651 -2;46659 -1;47346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14650 B16896.0;26312 B16896.1;29999 B16896.2;33367 B16896.3;36251 B16896.4;37230 B16896.5;4118\
    6 B16896.6;41236 B16896.7;42454 B16896.8;30022 B16896.9;36276 B16896.10;41263 B16896.11;42478 \
    B16896.12;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B16896.16;33373 B16896.17;4124\
    3 B16896.18;45126 B16896.19;45800 B16896.20;41243 B16896.21;46364 B16896.22;45800 B16896.23;46\
    629 B16896.24;36281 B16896.25;42501 B16896.26;45809 B16896.27;46651 B16896.28;42501 B16896.29;\
    46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (573465) 33554432, degreeTerms% "14649 1;1465\
    2 -1;26282 -1;33336 -1;29988 -1;36267 -1;37230 -1;41186 -2;41236 -1;42454 -2;33353 -1;4510\
    8 -1;41198 -1;45774 -1;41254 -1;45781 -2;46388 -1;46609 -2;29999 -1;36251 -1;41243 -1;4636\
    4 -1;45800 -1;46629 -1;36276 -1;42478 -1;42501 -1;46659 -1;46651 -1;47346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14652 B16896.0;26282 B16896.33;29988 B16896.34;29999 B16896.2;36251 B16896.4;33336 B16896\
      .35;36267 B16896.36;41186 B16896.6;42454 B16896.8;33353 B16896.37;41198 B16896.38;36276 \
      B16896.10;42478 B16896.12;45108 B16896.39;45774 B16896.40;45781 B16896.14;46609 B16896.1\
      6;37230 B16896.41;41236 B16896.42;41243 B16896.18;45800 B16896.20;41186 B16896.43;42454 \
      B16896.44;46364 B16896.22;46629 B16896.24;41254 B16896.45;46388 B16896.46;42501 B16896.2\
      6;46651 B16896.28;45781 B16896.47;46609 B16896.48;46659 B16896.30;47346 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (385867) 33554432, degreeTerms% "14649 1;1465\
    1 -1;26315 -1;33353 -2;37245 -1;41198 -2;30022 -2;36276 -2;41263 -2;42478 -2;45108 -1;4577\
    4 -1;41254 -2;45781 -2;46388 -2;46609 -2;36281 -1;42501 -2;45809 -1;46651 -2;46659 -1;4734\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14651 B16896.49;26315 B16896.50;33353 B16896.37;37245 B16896.51;41198 B16896.38;30022 B16\
      896.9;36276 B16896.10;41263 B16896.11;42478 B16896.12;33353 B16896.52;45108 B16896.39;41\
      198 B16896.53;45774 B16896.40;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B168\
      96.16;30022 B16896.54;41254 B16896.45;41263 B16896.55;46388 B16896.46;36281 B16896.25;42\
      501 B16896.26;45809 B16896.27;46651 B16896.28;36276 B16896.56;45781 B16896.47;42478 B168\
      96.57;46609 B16896.48;42501 B16896.29;46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (128945) 8388608, degreeTerms% "14649 1;1465\
    0 -1;26312 -1;37230 -1;33367 -1;41236 -1;33373 -1;41243 -2;45126 -1;45800 -2;29999 -1;4118\
    6 -1;36251 -1;42454 -1;46364 -1;46629 -1;30022 -1;41254 -1;41263 -1;46388 -1;36281 -1;4250\
    1 -2;45809 -1;46651 -2;36276 -1;45781 -1;42478 -1;46609 -1;46659 -1;47346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14650 B16896.0;26312 B16896.1;29999 B16896.2;33367 B16896.3;36251 B16896.4;37230 B16896.5;4118\
    6 B16896.6;41236 B16896.7;42454 B16896.8;30022 B16896.9;36276 B16896.10;41263 B16896.11;42478 \
    B16896.12;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B16896.16;33373 B16896.17;4124\
    3 B16896.18;45126 B16896.19;45800 B16896.20;41243 B16896.21;46364 B16896.22;45800 B16896.23;46\
    629 B16896.24;36281 B16896.25;42501 B16896.26;45809 B16896.27;46651 B16896.28;42501 B16896.29;\
    46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (139999) 67108864, degreeTerms% "14654 1;1465\
    8 -1;26283 -1;29989 -2;36252 -1;33338 -2;36269 -2;41187 -2;42456 -2;45109 -1;45775 -2;4661\
    0 -1;37231 -1;41237 -2;45802 -1;41194 -2;42466 -2;46367 -2;46632 -2;45790 -1;46621 -2;4734\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14658 B16896.49;26283 B16896.33;29989 B16896.34;29989 B16896.2;36252 B16896.4;33338 B16896.35;\
    36269 B16896.36;41187 B16896.6;42456 B16896.8;33338 B16896.37;41187 B16896.38;36269 B16896.10;\
    42456 B16896.12;45109 B16896.39;45775 B16896.40;45775 B16896.14;46610 B16896.16;37231 B16896.4\
    1;41237 B16896.42;41237 B16896.18;45802 B16896.20;41194 B16896.43;42466 B16896.44;46367 B16896\
    .22;46632 B16896.24;41194 B16896.45;46367 B16896.46;42466 B16896.58;46632 B16896.28;45790 B168\
    96.47;46621 B16896.48;46621 B16896.30;47347 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (204431) 16777216, degreeTerms% "14654 1;1465\
    7 -1;26305 -1;29989 -1;33368 -1;36252 -1;29998 -1;36269 -1;41242 -2;42456 -2;37239 -1;4118\
    7 -1;41205 -1;45775 -1;46389 -1;46610 -1;33370 -1;41237 -1;45127 -1;45802 -1;36259 -1;4246\
    6 -1;45803 -2;46632 -2;41248 -1;46367 -1;42486 -1;46621 -1;46652 -1;47347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14657 B16896.59;26305 B16896.60;29989 B16896.34;33368 B16896.3;36252 B16896.4;29998 B16896.61;\
    36269 B16896.36;41242 B16896.7;42456 B16896.8;37239 B16896.62;41187 B16896.38;41242 B16896.11;\
    42456 B16896.12;41205 B16896.53;45775 B16896.40;46389 B16896.15;46610 B16896.16;33370 B16896.6\
    3;41237 B16896.42;45127 B16896.19;45802 B16896.20;36259 B16896.64;42466 B16896.44;45803 B16896\
    .23;46632 B16896.24;41248 B16896.55;46367 B16896.46;45803 B16896.27;46632 B16896.28;42486 B168\
    96.57;46621 B16896.48;46652 B16896.31;47347 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (204431) 16777216, degreeTerms% "14654 1;1465\
    7 -1;26305 -1;29989 -1;33368 -1;36252 -1;37239 -1;41187 -1;41242 -2;42456 -2;29998 -1;3626\
    9 -1;41205 -1;45775 -1;46389 -1;46610 -1;33370 -1;41237 -1;45127 -1;45802 -1;41248 -1;4636\
    7 -1;45803 -2;46632 -2;36259 -1;42466 -1;42486 -1;46621 -1;46652 -1;47347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14657 B16896.59;26305 B16896.60;29989 B16896.34;33368 B16896.3;36252 B16896.4;29998 B16896.61;\
    36269 B16896.36;41242 B16896.7;42456 B16896.8;37239 B16896.62;41187 B16896.38;41242 B16896.11;\
    42456 B16896.12;41205 B16896.53;45775 B16896.40;46389 B16896.15;46610 B16896.16;33370 B16896.6\
    3;41237 B16896.42;45127 B16896.19;45802 B16896.20;36259 B16896.64;42466 B16896.44;45803 B16896\
    .23;46632 B16896.24;41248 B16896.55;46367 B16896.46;45803 B16896.27;46632 B16896.28;42486 B168\
    96.57;46621 B16896.48;46652 B16896.31;47347 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (254635) 16777216, degreeTerms% "14654 1;1465\
    6 -1;26291 -1;33338 -1;29998 -1;36269 -1;37239 -1;41187 -1;41242 -1;42456 -1;33355 -1;4510\
    9 -1;41205 -2;45775 -2;46389 -1;46610 -1;30007 -1;41194 -1;36259 -1;42466 -1;41248 -1;4636\
    7 -1;45803 -1;46632 -1;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14656 B16896.59;26291 B16896.65;33338 B16896.35;29998 B16896.61;36269 B16896.36;37239 B16\
      896.5;41187 B16896.6;41242 B16896.7;42456 B16896.8;33355 B16896.52;45109 B16896.39;4120\
      5 B16896.53;45775 B16896.40;41205 B16896.13;45775 B16896.14;46389 B16896.15;46610 B16896\
      .16;30007 B16896.66;41194 B16896.43;36259 B16896.64;42466 B16896.44;41248 B16896.21;4636\
      7 B16896.22;45803 B16896.23;46632 B16896.24;36278 B16896.56;45790 B16896.47;42486 B16896\
      .57;46621 B16896.48;42486 B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (254635) 16777216, degreeTerms% "14654 1;1465\
    6 -1;26291 -1;33338 -1;37239 -1;41187 -1;29998 -1;36269 -1;41242 -1;42456 -1;33355 -1;4510\
    9 -1;41205 -2;45775 -2;46389 -1;46610 -1;30007 -1;41194 -1;41248 -1;46367 -1;36259 -1;4246\
    6 -1;45803 -1;46632 -1;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14656 B16896.59;26291 B16896.65;33338 B16896.35;29998 B16896.61;36269 B16896.36;37239 B16\
      896.5;41187 B16896.6;41242 B16896.7;42456 B16896.8;33355 B16896.52;45109 B16896.39;4120\
      5 B16896.53;45775 B16896.40;41205 B16896.13;45775 B16896.14;46389 B16896.15;46610 B16896\
      .16;30007 B16896.66;41194 B16896.43;36259 B16896.64;42466 B16896.44;41248 B16896.21;4636\
      7 B16896.22;45803 B16896.23;46632 B16896.24;36278 B16896.56;45790 B16896.47;42486 B16896\
      .57;46621 B16896.48;42486 B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2108819) 33554432, degreeTerms% "14654 1;14655 \
    -1;26313 -1;37231 -1;33370 -2;41237 -2;45127 -1;45802 -1;30007 -2;41194 -2;36259 -2;42466 -2;4\
    1248 -2;46367 -2;45803 -2;46632 -2;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14655 B16896.49;26313 B16896.68;37231 B16896.41;33370 B16896.63;41237 B16896.42;33370 B16896.1\
    7;41237 B16896.18;45127 B16896.19;45802 B16896.20;30007 B16896.66;41194 B16896.43;36259 B16896\
    .64;42466 B16896.44;41248 B16896.21;46367 B16896.22;45803 B16896.23;46632 B16896.24;30007 B168\
    96.69;41194 B16896.45;41248 B16896.55;46367 B16896.46;36259 B16896.25;42466 B16896.58;45803 B1\
    6896.27;46632 B16896.28;36278 B16896.56;45790 B16896.47;42486 B16896.57;46621 B16896.48;42486 \
    B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-848805) 33554432, degreeTerms% "14659 1;14\
    665 -1;26284 -1;29990 -1;30000 -1;36253 -1;33337 -1;36268 -1;41188 -1;42457 -1;33344 -1;41\
    199 -1;36272 -1;42479 -1;45110 -1;45776 -1;45783 -1;46611 -1;37226 -1;41229 -1;41230 -1;45\
    801 -1;41190 -1;42462 -1;46365 -1;46631 -1;41232 -1;46374 -1;42496 -1;46645 -1;45785 -1;46\
    617 -1;46650 -1;47348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14665 B16896.49;26284 B16896.33;29990 B16896.34;30000 B16896.2;36253 B16896.4;33337 B16896.35;\
    36268 B16896.36;41188 B16896.6;42457 B16896.8;33344 B16896.37;41199 B16896.38;36272 B16896.10;\
    42479 B16896.12;45110 B16896.39;45776 B16896.40;45783 B16896.14;46611 B16896.16;37226 B16896.4\
    1;41229 B16896.42;41230 B16896.18;45801 B16896.20;41190 B16896.43;42462 B16896.44;46365 B16896\
    .22;46631 B16896.24;41232 B16896.45;46374 B16896.46;42496 B16896.26;46645 B16896.28;45785 B168\
    96.47;46617 B16896.48;46650 B16896.70;47348 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (560455) 67108864, degreeTerms% "14659 1;14664 -\
    1;26304 -1;29990 -1;33369 -1;36253 -1;29996 -1;36268 -1;41241 -1;42457 -1;37246 -1;41199 -1;41\
    262 -1;42479 -1;41207 -1;45776 -1;46392 -1;46611 -1;33350 -1;41229 -1;45121 -1;45801 -1;36257 \
    -1;42462 -1;45796 -1;46631 -1;41218 -1;46374 -1;45798 -1;46645 -1;42480 -1;46617 -1;46626 -1;4\
    7348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14664 B16896.49;26304 B16896.60;29990 B16896.34;33369 B16896.3;36253 B16896.4;29996 B16896.61;\
    36268 B16896.36;41241 B16896.7;42457 B16896.8;37246 B16896.51;41199 B16896.38;41262 B16896.11;\
    42479 B16896.12;41207 B16896.53;45776 B16896.40;46392 B16896.15;46611 B16896.16;33350 B16896.7\
    1;41229 B16896.42;45121 B16896.72;45801 B16896.20;36257 B16896.64;42462 B16896.44;45796 B16896\
    .73;46631 B16896.24;41218 B16896.55;46374 B16896.46;45798 B16896.74;46645 B16896.28;42480 B168\
    96.57;46617 B16896.48;46626 B16896.31;47348 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (462881) 33554432, degreeTerms% "14659 1;14663 -\
    1;26308 -1;30000 -1;33369 -1;36253 -1;37238 -1;41188 -1;41241 -1;42457 -1;30021 -1;36272 -1;41\
    262 -1;42479 -1;41256 -1;45783 -1;46392 -1;46611 -1;33352 -1;41230 -1;45121 -1;45801 -1;41213 \
    -1;46365 -1;45796 -1;46631 -1;36275 -1;42496 -1;45798 -1;46645 -1;42491 -1;46650 -1;46626 -1;4\
    7348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14663 B16896.49;26308 B16896.1;30000 B16896.2;33369 B16896.3;36253 B16896.4;37238 B16896.5;411\
    88 B16896.6;41241 B16896.7;42457 B16896.8;30021 B16896.9;36272 B16896.10;41262 B16896.11;4247\
    9 B16896.12;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B16896.16;33352 B16896.75;41\
    230 B16896.18;45121 B16896.72;45801 B16896.20;41213 B16896.21;46365 B16896.22;45796 B16896.73;\
    46631 B16896.24;36275 B16896.76;42496 B16896.26;45798 B16896.74;46645 B16896.28;42491 B16896.2\
    9;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (320009) 33554432, degreeTerms% "14659 1;14662 -\
    1;26289 -1;33337 -1;29996 -1;36268 -1;37238 -1;41188 -1;41241 -1;42457 -1;33359 -1;45110 -1;41\
    207 -1;45776 -1;41256 -1;45783 -1;46392 -1;46611 -1;30002 -1;41190 -1;36257 -1;42462 -1;41213 \
    -1;46365 -1;45796 -1;46631 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;46650 -1;46626 -1;4\
    7348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14662 B16896.49;26289 B16896.65;33337 B16896.35;29996 B16896.61;36268 B16896.36;37238 B16\
      896.5;41188 B16896.6;41241 B16896.7;42457 B16896.8;33359 B16896.52;45110 B16896.39;4120\
      7 B16896.53;45776 B16896.40;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B16896\
      .16;30002 B16896.66;41190 B16896.43;36257 B16896.64;42462 B16896.44;41213 B16896.21;4636\
      5 B16896.22;45796 B16896.73;46631 B16896.24;36264 B16896.56;45785 B16896.47;42480 B16896\
      .57;46617 B16896.48;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (93843) 33554432, degreeTerms% "14659 1;1466\
    1 -1;26311 -1;33344 -1;37246 -1;41199 -1;30021 -1;36272 -1;41262 -1;42479 -1;33359 -1;4511\
    0 -1;41207 -1;45776 -1;41256 -1;45783 -1;46392 -1;46611 -1;30013 -1;41232 -1;41218 -1;4637\
    4 -1;36275 -1;42496 -1;45798 -1;46645 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;4665\
    0 -1;46626 -1;47348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14661 B16896.49;26311 B16896.77;33344 B16896.37;37246 B16896.51;41199 B16896.38;30021 B16\
      896.9;36272 B16896.10;41262 B16896.11;42479 B16896.12;33359 B16896.52;45110 B16896.39;41\
      207 B16896.53;45776 B16896.40;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B168\
      96.16;30013 B16896.54;41232 B16896.45;41218 B16896.55;46374 B16896.46;36275 B16896.76;42\
      496 B16896.26;45798 B16896.74;46645 B16896.28;36264 B16896.56;45785 B16896.47;42480 B168\
      96.57;46617 B16896.48;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (46587) 4194304, degreeTerms% "14659 1;1466\
    0 -1;26296 -1;37226 -1;33350 -1;41229 -1;33352 -1;41230 -1;45121 -1;45801 -1;30002 -1;4119\
    0 -1;36257 -1;42462 -1;41213 -1;46365 -1;45796 -1;46631 -1;30013 -1;41232 -1;41218 -1;4637\
    4 -1;36275 -1;42496 -1;45798 -1;46645 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;4665\
    0 -1;46626 -1;47348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14660 B16896.49;26296 B16896.68;37226 B16896.41;33350 B16896.71;41229 B16896.42;33352 B16896.7\
    5;41230 B16896.18;45121 B16896.72;45801 B16896.20;30002 B16896.66;41190 B16896.43;36257 B16896\
    .64;42462 B16896.44;41213 B16896.21;46365 B16896.22;45796 B16896.73;46631 B16896.24;30013 B168\
    96.54;41232 B16896.45;41218 B16896.55;46374 B16896.46;36275 B16896.76;42496 B16896.26;45798 B1\
    6896.74;46645 B16896.28;36264 B16896.56;45785 B16896.47;42480 B16896.57;46617 B16896.48;42491 \
    B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (907951) 67108864, degreeTerms% "14666 1;1466\
    9 -1;26286 -1;29992 -1;29994 -1;36254 -2;33340 -1;41191 -1;42458 -1;33357 -1;41202 -2;3625\
    6 -1;42461 -2;45114 -1;45777 -2;45784 -1;46612 -2;37236 -1;41203 -1;41197 -1;46368 -1;4125\
    7 -1;46390 -1;42484 -1;46615 -2;45789 -1;46655 -1;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14669 B16896.78;26286 B16896.33;29992 B16896.34;29994 B16896.79;36254 B16896.4;33340 B168\
      96.35;36254 B16896.36;41191 B16896.6;42458 B16896.8;33357 B16896.37;41202 B16896.38;3625\
      6 B16896.10;42461 B16896.80;45114 B16896.39;45777 B16896.40;45784 B16896.14;46612 B16896\
      .16;37236 B16896.41;41202 B16896.42;41203 B16896.18;45777 B16896.20;41197 B16896.43;4246\
      1 B16896.44;46368 B16896.22;46612 B16896.24;41257 B16896.45;46390 B16896.46;42484 B16896\
      .26;46615 B16896.28;45789 B16896.47;46615 B16896.48;46655 B16896.30;47349 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (907951) 67108864, degreeTerms% "14666 1;1466\
    9 -1;26286 -1;29992 -1;33340 -1;36254 -2;29994 -1;41191 -1;42458 -1;37236 -1;41202 -2;4119\
    7 -1;42461 -2;41203 -1;45777 -2;46368 -1;46612 -2;33357 -1;45114 -1;36256 -1;45784 -1;4125\
    7 -1;46390 -1;45789 -1;46615 -2;42484 -1;46655 -1;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14669 B16896.78;26286 B16896.33;29992 B16896.34;29994 B16896.79;36254 B16896.4;33340 B168\
      96.35;36254 B16896.36;41191 B16896.6;42458 B16896.8;33357 B16896.37;41202 B16896.38;3625\
      6 B16896.10;42461 B16896.80;45114 B16896.39;45777 B16896.40;45784 B16896.14;46612 B16896\
      .16;37236 B16896.41;41202 B16896.42;41203 B16896.18;45777 B16896.20;41197 B16896.43;4246\
      1 B16896.44;46368 B16896.22;46612 B16896.24;41257 B16896.45;46390 B16896.46;42484 B16896\
      .26;46615 B16896.28;45789 B16896.47;46615 B16896.48;46655 B16896.30;47349 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (330149) 33554432, degreeTerms% "14666 1;1466\
    8 -1;26288 -1;29994 -1;33340 -1;36254 -1;37233 -1;41191 -2;42458 -1;30006 -1;36256 -1;4119\
    7 -1;42461 -1;41245 -2;45784 -2;46368 -2;46612 -2;33360 -1;41203 -1;45114 -1;45777 -1;3628\
    0 -1;42484 -1;45789 -1;46615 -1;42502 -1;46655 -2;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14668 B16896.78;26288 B16896.1;29994 B16896.79;33340 B16896.3;36254 B16896.4;37233 B16896\
      .81;41191 B16896.6;41191 B16896.7;42458 B16896.8;30006 B16896.9;36256 B16896.10;41197 B1\
      6896.11;42461 B16896.80;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;\
      33360 B16896.17;41203 B16896.18;45114 B16896.19;45777 B16896.20;41245 B16896.21;46368 B1\
      6896.22;45784 B16896.23;46612 B16896.24;36280 B16896.25;42484 B16896.26;45789 B16896.27;\
      46615 B16896.28;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (330149) 33554432, degreeTerms% "14666 1;1466\
    8 -1;26288 -1;33340 -1;29994 -1;36254 -1;37233 -1;41191 -2;42458 -1;33360 -1;45114 -1;4120\
    3 -1;45777 -1;41245 -2;45784 -2;46368 -2;46612 -2;30006 -1;41197 -1;36256 -1;42461 -1;3628\
    0 -1;45789 -1;42484 -1;46615 -1;42502 -1;46655 -2;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14668 B16896.78;26288 B16896.1;29994 B16896.79;33340 B16896.3;36254 B16896.4;37233 B16896\
      .81;41191 B16896.6;41191 B16896.7;42458 B16896.8;30006 B16896.9;36256 B16896.10;41197 B1\
      6896.11;42461 B16896.80;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;\
      33360 B16896.17;41203 B16896.18;45114 B16896.19;45777 B16896.20;41245 B16896.21;46368 B1\
      6896.22;45784 B16896.23;46612 B16896.24;36280 B16896.25;42484 B16896.26;45789 B16896.27;\
      46615 B16896.28;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-132317) 67108864, degreeTerms% "14666 1;14667 -\
    1;26314 -1;33357 -1;37236 -1;41202 -1;30006 -1;36256 -1;41197 -1;42461 -1;33360 -1;45114 -1;41\
    203 -1;45777 -1;41245 -1;45784 -1;46368 -1;46612 -1;30023 -1;41257 -2;46390 -1;36280 -2;42484 \
    -2;45789 -2;46615 -2;42502 -1;46655 -2;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14667 B16896.78;26314 B16896.50;33357 B16896.37;37236 B16896.51;41202 B16896.38;30006 B16\
      896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;33360 B16896.52;45114 B16896.39;41\
      203 B16896.53;45777 B16896.40;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B168\
      96.16;30023 B16896.69;41257 B16896.45;41257 B16896.55;46390 B16896.46;36280 B16896.25;42\
      484 B16896.26;45789 B16896.27;46615 B16896.28;36280 B16896.56;45789 B16896.47;42484 B168\
      96.57;46615 B16896.48;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-132317) 67108864, degreeTerms% "14666 1;14667 -\
    1;26314 -1;37236 -1;33357 -1;41202 -1;33360 -1;41203 -1;45114 -1;45777 -1;30006 -1;41197 -1;36\
    256 -1;42461 -1;41245 -1;46368 -1;45784 -1;46612 -1;30023 -1;41257 -2;46390 -1;36280 -2;42484 \
    -2;45789 -2;46615 -2;42502 -1;46655 -2;47349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14667 B16896.78;26314 B16896.50;33357 B16896.37;37236 B16896.51;41202 B16896.38;30006 B16\
      896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;33360 B16896.52;45114 B16896.39;41\
      203 B16896.53;45777 B16896.40;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B168\
      96.16;30023 B16896.69;41257 B16896.45;41257 B16896.55;46390 B16896.46;36280 B16896.25;42\
      484 B16896.26;45789 B16896.27;46615 B16896.28;36280 B16896.56;45789 B16896.47;42484 B168\
      96.57;46615 B16896.48;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (29043) 8388608, degreeTerms% "14670 1;14673 \
    -1;26287 -1;29993 -1;30005 -1;36255 -1;33341 -1;36262 -1;41196 -2;42460 -2;33347 -1;41201 \
    -1;36274 -1;42482 -1;45112 -1;45778 -1;45788 -2;46614 -2;37237 -1;41212 -1;41247 -1;45794 \
    -1;46369 -1;46623 -1;41215 -1;46377 -1;42493 -1;46647 -1;46628 -1;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14673 B16896.0;26287 B16896.33;29993 B16896.34;30005 B16896.2;36255 B16896.4;33341 B16896\
      .35;36262 B16896.36;41196 B16896.6;42460 B16896.8;33347 B16896.83;41201 B16896.38;36274 \
      B16896.84;42482 B16896.12;45112 B16896.39;45778 B16896.40;45788 B16896.14;46614 B16896.1\
      6;37237 B16896.41;41212 B16896.42;41247 B16896.18;45794 B16896.20;41196 B16896.43;42460 \
      B16896.44;46369 B16896.22;46623 B16896.24;41215 B16896.45;46377 B16896.85;42493 B16896.5\
      8;46647 B16896.86;45788 B16896.47;46614 B16896.48;46628 B16896.30;47350 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (76635) 33554432, degreeTerms% "14670 1;14674 -1;\
    26294 -1;29993 -2;33349 -2;36255 -2;36262 -1;41212 -2;42460 -2;37228 -1;41201 -2;41235 -2;4248\
    2 -2;45778 -1;46377 -2;46614 -2;45120 -1;45794 -2;46623 -1;45807 -1;46647 -2;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14674 B16896.49;26294 B16896.60;29993 B16896.34;33349 B16896.3;36255 B16896.4;29993 B16896.61;\
    36262 B16896.36;41212 B16896.7;42460 B16896.8;37228 B16896.51;41201 B16896.38;41235 B16896.11;\
    42482 B16896.12;41201 B16896.53;45778 B16896.40;46377 B16896.87;46614 B16896.16;33349 B16896.6\
    3;41212 B16896.42;45120 B16896.19;45794 B16896.20;36255 B16896.64;42460 B16896.44;45794 B16896\
    .23;46623 B16896.24;41235 B16896.55;46377 B16896.85;45807 B16896.27;46647 B16896.86;42482 B168\
    96.57;46614 B16896.48;46647 B16896.88;47350 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1073709) 33554432, degreeTerms% "14670 1;14671 \
    -1;26310 -1;30005 -1;33349 -1;36255 -1;37237 -1;41196 -1;41212 -1;42460 -1;30014 -1;36274 -1;4\
    1235 -1;42482 -1;41215 -1;45788 -1;46377 -1;46614 -1;33372 -1;41247 -2;45120 -1;45794 -2;4636\
    9 -1;46623 -1;36266 -1;42493 -2;45807 -1;46647 -2;46628 -1;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14671 B16896.0;26310 B16896.89;30005 B16896.2;33349 B16896.3;36255 B16896.4;37237 B16896.5;411\
    96 B16896.6;41212 B16896.7;42460 B16896.8;30014 B16896.90;36274 B16896.84;41235 B16896.11;4248\
    2 B16896.12;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;33372 B16896.17;41\
    247 B16896.18;45120 B16896.19;45794 B16896.20;41247 B16896.21;46369 B16896.22;45794 B16896.23;\
    46623 B16896.24;36266 B16896.25;42493 B16896.58;45807 B16896.27;46647 B16896.86;42493 B16896.6\
    7;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (29043) 8388608, degreeTerms% "14670 1;14673 \
    -1;26287 -1;33341 -1;29993 -1;36262 -1;37237 -1;41196 -2;41212 -1;42460 -2;33347 -1;45112 \
    -1;41201 -1;45778 -1;41215 -1;45788 -2;46377 -1;46614 -2;30005 -1;36255 -1;41247 -1;46369 \
    -1;45794 -1;46623 -1;36274 -1;42482 -1;42493 -1;46628 -1;46647 -1;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14673 B16896.0;26287 B16896.33;29993 B16896.34;30005 B16896.2;36255 B16896.4;33341 B16896\
      .35;36262 B16896.36;41196 B16896.6;42460 B16896.8;33347 B16896.83;41201 B16896.38;36274 \
      B16896.84;42482 B16896.12;45112 B16896.39;45778 B16896.40;45788 B16896.14;46614 B16896.1\
      6;37237 B16896.41;41212 B16896.42;41247 B16896.18;45794 B16896.20;41196 B16896.43;42460 \
      B16896.44;46369 B16896.22;46623 B16896.24;41215 B16896.45;46377 B16896.85;42493 B16896.5\
      8;46647 B16896.86;45788 B16896.47;46614 B16896.48;46628 B16896.30;47350 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-833523) 67108864, degreeTerms% "14670 1;14672 \
    -1;26297 -1;33347 -2;37228 -1;41201 -2;30014 -2;36274 -2;41235 -2;42482 -2;45112 -1;45778 -1;4\
    1215 -2;45788 -2;46377 -2;46614 -2;36266 -1;42493 -2;45807 -1;46647 -2;46628 -1;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14672 B16896.49;26297 B16896.50;33347 B16896.83;37228 B16896.51;41201 B16896.38;30014 B16896.9\
    0;36274 B16896.84;41235 B16896.11;42482 B16896.12;33347 B16896.91;45112 B16896.39;41201 B16896\
    .53;45778 B16896.40;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;30014 B168\
    96.69;41215 B16896.45;41235 B16896.55;46377 B16896.85;36266 B16896.25;42493 B16896.58;45807 B1\
    6896.27;46647 B16896.86;36274 B16896.92;45788 B16896.47;42482 B16896.57;46614 B16896.48;42493 \
    B16896.67;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1073709) 33554432, degreeTerms% "14670 1;1\
    4671 -1;26310 -1;37237 -1;33349 -1;41212 -1;33372 -1;41247 -2;45120 -1;45794 -2;30005 -1;4\
    1196 -1;36255 -1;42460 -1;46369 -1;46623 -1;30014 -1;41215 -1;41235 -1;46377 -1;36266 -1;4\
    2493 -2;45807 -1;46647 -2;36274 -1;45788 -1;42482 -1;46614 -1;46628 -1;47350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14671 B16896.0;26310 B16896.89;30005 B16896.2;33349 B16896.3;36255 B16896.4;37237 B16896.5;411\
    96 B16896.6;41212 B16896.7;42460 B16896.8;30014 B16896.90;36274 B16896.84;41235 B16896.11;4248\
    2 B16896.12;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;33372 B16896.17;41\
    247 B16896.18;45120 B16896.19;45794 B16896.20;41247 B16896.21;46369 B16896.22;45794 B16896.23;\
    46623 B16896.24;36266 B16896.25;42493 B16896.58;45807 B16896.27;46647 B16896.86;42493 B16896.6\
    7;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -\
    1;26290 -1;29997 -1;30003 -1;36258 -2;33342 -1;36270 -1;41192 -3;42464 -3;33358 -1;41208 -1;42\
    481 -1;45115 -1;45779 -1;45787 -3;46618 -3;37234 -1;41239 -2;46370 -1;46634 -2;46391 -1;47351 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;\
    36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;\
    42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.4\
    1;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896\
    .22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B168\
    96.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-229253) 67108864, degreeTerms% "14675 1;14677 \
    -1;26306 -1;29997 -2;33358 -2;36258 -2;36270 -1;41239 -2;42464 -2;37247 -1;41208 -4;42481 -2;4\
    5779 -2;46391 -2;46618 -4;45115 -1;45787 -2;46634 -1;47351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14677 B16896.95;26306 B16896.60;29997 B16896.34;33358 B16896.96;36258 B16896.4;29997 B168\
      96.61;36270 B16896.36;41239 B16896.7;42464 B16896.8;37247 B16896.51;41208 B16896.38;4120\
      8 B16896.11;42481 B16896.12;41208 B16896.53;45779 B16896.40;46391 B16896.97;46618 B16896\
      .16;33358 B16896.71;41239 B16896.42;45115 B16896.98;45787 B16896.94;36258 B16896.64;4246\
      4 B16896.44;45787 B16896.73;46634 B16896.24;41208 B16896.55;46391 B16896.46;45779 B16896\
      .27;46618 B16896.86;42481 B16896.57;46618 B16896.48;46618 B16896.88;47351 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -\
    1;26290 -1;30003 -1;33358 -1;36258 -2;37234 -1;41192 -3;41239 -2;42464 -3;29997 -1;41208 -1;42\
    481 -1;45787 -3;46391 -1;46618 -3;33342 -1;45115 -1;46370 -1;46634 -2;36270 -1;45779 -1;47351 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;\
    36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;\
    42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.4\
    1;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896\
    .22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B168\
    96.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -\
    1;26290 -1;33342 -1;29997 -1;36270 -1;37234 -1;41192 -3;41239 -2;42464 -3;33358 -1;45115 -1;41\
    208 -1;45779 -1;45787 -3;46391 -1;46618 -3;30003 -1;36258 -2;46370 -1;46634 -2;42481 -1;47351 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;\
    36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;\
    42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.4\
    1;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896\
    .22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B168\
    96.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-229253) 67108864, degreeTerms% "14675 1;14677 -\
    1;26306 -1;33358 -2;37247 -1;41208 -4;29997 -2;36258 -2;42481 -2;45115 -1;45779 -2;41239 -2;45\
    787 -2;46391 -2;46618 -4;36270 -1;42464 -2;46634 -1;47351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14677 B16896.95;26306 B16896.60;29997 B16896.34;33358 B16896.96;36258 B16896.4;29997 B168\
      96.61;36270 B16896.36;41239 B16896.7;42464 B16896.8;37247 B16896.51;41208 B16896.38;4120\
      8 B16896.11;42481 B16896.12;41208 B16896.53;45779 B16896.40;46391 B16896.97;46618 B16896\
      .16;33358 B16896.71;41239 B16896.42;45115 B16896.98;45787 B16896.94;36258 B16896.64;4246\
      4 B16896.44;45787 B16896.73;46634 B16896.24;41208 B16896.55;46391 B16896.46;45779 B16896\
      .27;46618 B16896.86;42481 B16896.57;46618 B16896.48;46618 B16896.88;47351 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;1467\
    6 -1;26290 -1;37234 -1;33358 -1;41239 -2;33342 -1;41192 -3;45115 -1;45787 -3;30003 -1;3625\
    8 -2;42464 -3;46370 -1;46634 -2;29997 -1;41208 -1;46391 -1;36270 -1;45779 -1;46618 -3;4248\
    1 -1;47351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;\
    36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;\
    42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.4\
    1;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896\
    .22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B168\
    96.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-500111) 33554432, degreeTerms% "14678 1;14679 -\
    1;26292 -1;30008 -2;36260 -1;33343 -2;36271 -2;41209 -2;42487 -2;45116 -1;45793 -2;46622 -1;37\
    225 -1;41228 -4;45805 -2;42494 -2;46372 -2;46644 -4;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14679 B16896.99;26292 B16896.33;30008 B16896.34;30008 B16896.2;36260 B16896.4;33343 B16896.35;\
    36271 B16896.36;41209 B16896.6;42487 B16896.8;33343 B16896.37;41209 B16896.38;36271 B16896.10;\
    42487 B16896.12;45116 B16896.39;45793 B16896.40;45793 B16896.14;46622 B16896.16;37225 B16896.4\
    1;41228 B16896.42;41228 B16896.18;45805 B16896.20;41228 B16896.43;42494 B16896.100;46372 B1689\
    6.22;46644 B16896.24;41228 B16896.45;46372 B16896.46;42494 B16896.26;46644 B16896.28;45805 B16\
    896.47;46644 B16896.101;46644 B16896.70;47352 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;1468\
    0 -1;26307 -1;30008 -1;33371 -1;36260 -1;30020 -1;36271 -2;41261 -3;42487 -3;37248 -1;4120\
    9 -2;45793 -3;46393 -1;46622 -2;33343 -1;41228 -1;45116 -1;45805 -1;42494 -1;46644 -3;4637\
    2 -1;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B1689\
      6.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;4126\
      1 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896\
      .16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;424\
      94 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B168\
      96.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;1468\
    0 -1;26307 -1;30008 -1;33371 -1;36260 -1;37248 -1;41209 -2;41261 -3;42487 -3;30020 -1;3627\
    1 -2;45793 -3;46393 -1;46622 -2;33343 -1;41228 -1;45116 -1;45805 -1;46372 -1;46644 -3;4249\
    4 -1;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B1689\
      6.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;4126\
      1 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896\
      .16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;424\
      94 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B168\
      96.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;1468\
    0 -1;26307 -1;33343 -1;30020 -1;36271 -2;37248 -1;41209 -2;41261 -3;42487 -3;33371 -1;4511\
    6 -1;45793 -3;46393 -1;46622 -2;30008 -1;41228 -1;42494 -1;46372 -1;46644 -3;36260 -1;4580\
    5 -1;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B1689\
      6.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;4126\
      1 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896\
      .16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;424\
      94 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B168\
      96.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;1468\
    0 -1;26307 -1;33343 -1;37248 -1;41209 -2;30020 -1;36271 -2;41261 -3;42487 -3;33371 -1;4511\
    6 -1;45793 -3;46393 -1;46622 -2;30008 -1;41228 -1;46372 -1;42494 -1;46644 -3;36260 -1;4580\
    5 -1;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B1689\
      6.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;4126\
      1 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896\
      .16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;424\
      94 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B168\
      96.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-500111) 33554432, degreeTerms% "14678 1;14679 -\
    1;26292 -1;37225 -1;33343 -2;41228 -4;45116 -1;45805 -2;30008 -2;36271 -2;42494 -2;41209 -2;46\
    372 -2;45793 -2;46644 -4;36260 -1;42487 -2;46622 -1;47352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14679 B16896.99;26292 B16896.33;30008 B16896.34;30008 B16896.2;36260 B16896.4;33343 B16896.35;\
    36271 B16896.36;41209 B16896.6;42487 B16896.8;33343 B16896.37;41209 B16896.38;36271 B16896.10;\
    42487 B16896.12;45116 B16896.39;45793 B16896.40;45793 B16896.14;46622 B16896.16;37225 B16896.4\
    1;41228 B16896.42;41228 B16896.18;45805 B16896.20;41228 B16896.43;42494 B16896.100;46372 B1689\
    6.22;46644 B16896.24;41228 B16896.45;46372 B16896.46;42494 B16896.26;46644 B16896.28;45805 B16\
    896.47;46644 B16896.101;46644 B16896.70;47352 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -\
    1;26295 -1;30010 -1;30012 -1;36263 -2;33351 -1;41217 -1;42488 -1;33346 -1;41211 -3;36273 -1;42\
    489 -3;45118 -1;45795 -3;45797 -1;46625 -3;37229 -1;41234 -2;46378 -1;46375 -1;46646 -2;47353 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;\
    36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;\
    42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.\
    41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B168\
    96.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B1\
    6896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -\
    1;26295 -1;30010 -1;33351 -1;36263 -2;30012 -1;41217 -1;42488 -1;37229 -1;41211 -3;41234 -2;42\
    489 -3;45795 -3;46378 -1;46625 -3;33346 -1;45118 -1;36273 -1;45797 -1;46375 -1;46646 -2;47353 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;\
    36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;\
    42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.\
    41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B168\
    96.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B1\
    6896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2363353) 33554432, degreeTerms% "14681 1;1\
    4683 -1;26309 -1;30012 -2;33351 -2;36263 -2;37249 -1;41217 -4;42488 -2;36273 -1;41234 -2;4\
    2489 -2;45797 -2;46378 -2;46625 -4;45118 -1;45795 -2;46646 -1;47353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14683 B16896.78;26309 B16896.1;30012 B16896.2;33351 B16896.3;36263 B16896.4;37249 B16896.81;41\
    217 B16896.6;41217 B16896.7;42488 B16896.8;30012 B16896.90;36273 B16896.10;41234 B16896.11;424\
    89 B16896.12;41217 B16896.13;45797 B16896.14;46378 B16896.82;46625 B16896.16;33351 B16896.75;4\
    1234 B16896.18;45118 B16896.107;45795 B16896.20;41217 B16896.21;46378 B16896.22;45797 B16896.2\
    3;46625 B16896.24;36263 B16896.76;42489 B16896.58;45795 B16896.74;46646 B16896.28;42488 B16896\
    .67;46625 B16896.70;46625 B16896.88;47353 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2363353) 33554432, degreeTerms% "14681 1;1\
    4683 -1;26309 -1;33351 -2;30012 -2;36263 -2;37249 -1;41217 -4;42488 -2;45118 -1;41234 -2;4\
    5795 -2;45797 -2;46378 -2;46625 -4;36273 -1;42489 -2;46646 -1;47353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14683 B16896.78;26309 B16896.1;30012 B16896.2;33351 B16896.3;36263 B16896.4;37249 B16896.81;41\
    217 B16896.6;41217 B16896.7;42488 B16896.8;30012 B16896.90;36273 B16896.10;41234 B16896.11;424\
    89 B16896.12;41217 B16896.13;45797 B16896.14;46378 B16896.82;46625 B16896.16;33351 B16896.75;4\
    1234 B16896.18;45118 B16896.107;45795 B16896.20;41217 B16896.21;46378 B16896.22;45797 B16896.2\
    3;46625 B16896.24;36263 B16896.76;42489 B16896.58;45795 B16896.74;46646 B16896.28;42488 B16896\
    .67;46625 B16896.70;46625 B16896.88;47353 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 \
    -1;26295 -1;33346 -1;37229 -1;41211 -3;30012 -1;36273 -1;41234 -2;42489 -3;33351 -1;45118 -1;4\
    5795 -3;41217 -1;45797 -1;46378 -1;46625 -3;30010 -1;46375 -1;36263 -2;46646 -2;42488 -1;4735\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;\
    36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;\
    42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.\
    41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B168\
    96.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B1\
    6896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 \
    -1;26295 -1;37229 -1;33346 -1;41211 -3;33351 -1;41234 -2;45118 -1;45795 -3;30012 -1;36273 -1;4\
    2489 -3;41217 -1;46378 -1;45797 -1;46625 -3;30010 -1;46375 -1;36263 -2;46646 -2;42488 -1;4735\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;\
    36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;\
    42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.\
    41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B168\
    96.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B1\
    6896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-619555) 33554432, degreeTerms% "14684 1;14687 \
    -1;26316 -1;30024 -1;30067 -1;36282 -2;33452 -1;41355 -1;42503 -1;33596 -1;41264 -2;36464 -1;4\
    2560 -2;45196 -1;45812 -2;45884 -1;46660 -2;37328 -1;41662 -1;41950 -1;46394 -1;42157 -1;4646\
    5 -1;43147 -1;46895 -2;46635 -1;47375 -1;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14687 B16896.108;26316 B16896.109;30024 B16896.110;30067 B16896.111;36282 B16896.112;33452 B16\
    896.113;36282 B16896.114;41355 B16896.115;42503 B16896.116;33596 B16896.117;41264 B16896.118;3\
    6464 B16896.119;42560 B16896.120;45196 B16896.121;45812 B16896.122;45884 B16896.123;46660 B168\
    96.124;37328 B16896.125;41264 B16896.126;41662 B16896.127;45812 B16896.128;41950 B16896.129;42\
    560 B16896.130;46394 B16896.131;46660 B16896.132;42157 B16896.133;46465 B16896.134;43147 B1689\
    6.135;46895 B16896.136;46635 B16896.137;46895 B16896.138;47375 B16896.139;47474 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-619555) 33554432, degreeTerms% "14684 1;14687 \
    -1;26316 -1;30024 -1;33452 -1;36282 -2;30067 -1;41355 -1;42503 -1;37328 -1;41264 -2;41950 -1;4\
    2560 -2;41662 -1;45812 -2;46394 -1;46660 -2;33596 -1;45196 -1;36464 -1;45884 -1;42157 -1;4646\
    5 -1;46635 -1;46895 -2;43147 -1;47375 -1;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14687 B16896.108;26316 B16896.109;30024 B16896.110;30067 B16896.111;36282 B16896.112;33452 B16\
    896.113;36282 B16896.114;41355 B16896.115;42503 B16896.116;33596 B16896.117;41264 B16896.118;3\
    6464 B16896.119;42560 B16896.120;45196 B16896.121;45812 B16896.122;45884 B16896.123;46660 B168\
    96.124;37328 B16896.125;41264 B16896.126;41662 B16896.127;45812 B16896.128;41950 B16896.129;42\
    560 B16896.130;46394 B16896.131;46660 B16896.132;42157 B16896.133;46465 B16896.134;43147 B1689\
    6.135;46895 B16896.136;46635 B16896.137;46895 B16896.138;47375 B16896.139;47474 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-213205) 16777216, degreeTerms% "14684 1;14686 -\
    1;27090 -1;30067 -1;33452 -1;36282 -1;38945 -1;41355 -2;42503 -1;34094 -1;36464 -1;41950 -1;42\
    560 -1;45431 -2;45884 -2;46394 -2;46660 -2;39257 -1;41662 -1;45196 -1;45812 -1;42497 -1;43147 \
    -1;46635 -1;46895 -1;47354 -1;47375 -2;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14686 B16896.108;27090 B16896.141;30067 B16896.111;33452 B16896.142;36282 B16896.112;38945 B16\
    896.143;41355 B16896.115;41355 B16896.144;42503 B16896.116;34094 B16896.145;36464 B16896.119;4\
    1950 B16896.146;42560 B16896.120;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B168\
    96.124;39257 B16896.149;41662 B16896.127;45196 B16896.150;45812 B16896.128;45431 B16896.151;46\
    394 B16896.131;45884 B16896.152;46660 B16896.132;42497 B16896.153;43147 B16896.135;46635 B1689\
    6.154;46895 B16896.136;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-213205) 16777216, degreeTerms% "14684 1;14686 -\
    1;27090 -1;33452 -1;30067 -1;36282 -1;38945 -1;41355 -2;42503 -1;39257 -1;45196 -1;41662 -1;45\
    812 -1;45431 -2;45884 -2;46394 -2;46660 -2;34094 -1;41950 -1;36464 -1;42560 -1;42497 -1;46635 \
    -1;43147 -1;46895 -1;47354 -1;47375 -2;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14686 B16896.108;27090 B16896.141;30067 B16896.111;33452 B16896.142;36282 B16896.112;38945 B16\
    896.143;41355 B16896.115;41355 B16896.144;42503 B16896.116;34094 B16896.145;36464 B16896.119;4\
    1950 B16896.146;42560 B16896.120;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B168\
    96.124;39257 B16896.149;41662 B16896.127;45196 B16896.150;45812 B16896.128;45431 B16896.151;46\
    394 B16896.131;45884 B16896.152;46660 B16896.132;42497 B16896.153;43147 B16896.135;46635 B1689\
    6.154;46895 B16896.136;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-999029) 67108864, degreeTerms% "14684 1;14685 -\
    1;30557 -1;33596 -1;37328 -1;41264 -1;34094 -1;36464 -1;41950 -1;42560 -1;39257 -1;45196 -1;41\
    662 -1;45812 -1;45431 -1;45884 -1;46394 -1;46660 -1;37638 -1;42157 -2;46465 -1;42497 -2;43147 \
    -2;46635 -2;46895 -2;47354 -1;47375 -2;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14685 B16896.108;30557 B16896.157;33596 B16896.117;37328 B16896.158;41264 B16896.118;34094 B16\
    896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;39257 B16896.159;45196 B16896.121;4\
    1662 B16896.160;45812 B16896.122;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B168\
    96.124;37638 B16896.161;42157 B16896.133;42157 B16896.162;46465 B16896.134;42497 B16896.153;43\
    147 B16896.135;46635 B16896.154;46895 B16896.136;42497 B16896.163;46635 B16896.137;43147 B1689\
    6.164;46895 B16896.138;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-999029) 67108864, degreeTerms% "14684 1;14685 -\
    1;30557 -1;37328 -1;33596 -1;41264 -1;39257 -1;41662 -1;45196 -1;45812 -1;34094 -1;41950 -1;36\
    464 -1;42560 -1;45431 -1;46394 -1;45884 -1;46660 -1;37638 -1;42157 -2;46465 -1;42497 -2;43147 \
    -2;46635 -2;46895 -2;47354 -1;47375 -2;47474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14685 B16896.108;30557 B16896.157;33596 B16896.117;37328 B16896.158;41264 B16896.118;34094 B16\
    896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;39257 B16896.159;45196 B16896.121;4\
    1662 B16896.160;45812 B16896.122;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B168\
    96.124;37638 B16896.161;42157 B16896.133;42157 B16896.162;46465 B16896.134;42497 B16896.153;43\
    147 B16896.135;46635 B16896.154;46895 B16896.136;42497 B16896.163;46635 B16896.137;43147 B1689\
    6.164;46895 B16896.138;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1465343) 67108864, degreeTerms% "14688 1;14\
    694 -1;26317 -1;30025 -1;30069 -1;36283 -1;33441 -1;36286 -1;41356 -1;42504 -1;33598 -1;41\
    266 -1;36466 -1;42563 -1;45173 -1;45813 -1;45886 -1;46662 -1;37329 -1;41270 -1;41663 -1;45\
    816 -1;41927 -1;42565 -1;46395 -1;46665 -1;42158 -1;46468 -1;43149 -1;46898 -1;46604 -1;46\
    899 -1;47377 -1;47475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14694 B16896.165;26317 B16896.109;30025 B16896.110;30069 B16896.111;36283 B16896.112;33441 B16\
    896.113;36286 B16896.114;41356 B16896.115;42504 B16896.116;33598 B16896.117;41266 B16896.118;3\
    6466 B16896.119;42563 B16896.120;45173 B16896.121;45813 B16896.122;45886 B16896.123;46662 B168\
    96.124;37329 B16896.125;41270 B16896.126;41663 B16896.127;45816 B16896.128;41927 B16896.129;42\
    565 B16896.130;46395 B16896.131;46665 B16896.132;42158 B16896.133;46468 B16896.134;43149 B1689\
    6.135;46898 B16896.136;46604 B16896.137;46899 B16896.138;47377 B16896.139;47475 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1225915) 67108864, degreeTerms% "14688 1;14\
    693 -1;26321 -1;30025 -1;33459 -1;36283 -1;30072 -1;36286 -1;41360 -1;42504 -1;37335 -1;41\
    266 -1;41955 -1;42563 -1;41666 -1;45813 -1;46399 -1;46662 -1;33603 -1;41270 -1;45204 -1;45\
    816 -1;36467 -1;42565 -1;45888 -1;46665 -1;42166 -1;46468 -1;46637 -1;46898 -1;43151 -1;46\
    899 -1;47383 -1;47475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14693 B16896.165;26321 B16896.166;30025 B16896.110;33459 B16896.142;36283 B16896.112;30072 B16\
    896.167;36286 B16896.114;41360 B16896.144;42504 B16896.116;37335 B16896.158;41266 B16896.118;4\
    1955 B16896.146;42563 B16896.120;41666 B16896.160;45813 B16896.122;46399 B16896.148;46662 B168\
    96.124;33603 B16896.168;41270 B16896.126;45204 B16896.150;45816 B16896.128;36467 B16896.169;42\
    565 B16896.130;45888 B16896.152;46665 B16896.132;42166 B16896.162;46468 B16896.134;46637 B1689\
    6.154;46898 B16896.136;43151 B16896.164;46899 B16896.138;47383 B16896.156;47475 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-185069) 8388608, degreeTerms% "14688 1;1469\
    2 -1;27092 -1;30069 -1;33459 -1;36283 -1;38924 -1;41356 -1;41360 -1;42504 -1;34096 -1;3646\
    6 -1;41955 -1;42563 -1;45433 -1;45886 -1;46399 -1;46662 -1;39258 -1;41663 -1;45204 -1;4581\
    6 -1;45411 -1;46395 -1;45888 -1;46665 -1;42498 -1;43149 -1;46637 -1;46898 -1;47356 -1;4737\
    7 -1;47383 -1;47475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14692 B16896.165;27092 B16896.141;30069 B16896.111;33459 B16896.142;36283 B16896.112;38924 B16\
    896.170;41356 B16896.115;41360 B16896.144;42504 B16896.116;34096 B16896.145;36466 B16896.119;4\
    1955 B16896.146;42563 B16896.120;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B168\
    96.124;39258 B16896.149;41663 B16896.127;45204 B16896.150;45816 B16896.128;45411 B16896.151;46\
    395 B16896.131;45888 B16896.152;46665 B16896.132;42498 B16896.153;43149 B16896.135;46637 B1689\
    6.154;46898 B16896.136;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1409149) 67108864, degreeTerms% "14688 1;14\
    691 -1;27056 -1;33441 -1;30072 -1;36286 -1;38924 -1;41356 -1;41360 -1;42504 -1;39208 -1;45\
    173 -1;41666 -1;45813 -1;45433 -1;45886 -1;46399 -1;46662 -1;34034 -1;41927 -1;36467 -1;42\
    565 -1;45411 -1;46395 -1;45888 -1;46665 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47\
    377 -1;47383 -1;47475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14691 B16896.165;27056 B16896.171;33441 B16896.113;30072 B16896.167;36286 B16896.114;38924 B16\
    896.170;41356 B16896.115;41360 B16896.144;42504 B16896.116;39208 B16896.159;45173 B16896.121;4\
    1666 B16896.160;45813 B16896.122;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B168\
    96.124;34034 B16896.172;41927 B16896.129;36467 B16896.169;42565 B16896.130;45411 B16896.151;46\
    395 B16896.131;45888 B16896.152;46665 B16896.132;42474 B16896.163;46604 B16896.137;43151 B1689\
    6.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1001009) 67108864, degreeTerms% "14688 1;14\
    690 -1;30559 -1;33598 -1;37335 -1;41266 -1;34096 -1;36466 -1;41955 -1;42563 -1;39208 -1;45\
    173 -1;41666 -1;45813 -1;45433 -1;45886 -1;46399 -1;46662 -1;37639 -1;42158 -1;42166 -1;46\
    468 -1;42498 -1;43149 -1;46637 -1;46898 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47\
    377 -1;47383 -1;47475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14690 B16896.165;30559 B16896.157;33598 B16896.117;37335 B16896.158;41266 B16896.118;34096 B16\
    896.145;36466 B16896.119;41955 B16896.146;42563 B16896.120;39208 B16896.159;45173 B16896.121;4\
    1666 B16896.160;45813 B16896.122;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B168\
    96.124;37639 B16896.161;42158 B16896.133;42166 B16896.162;46468 B16896.134;42498 B16896.153;43\
    149 B16896.135;46637 B16896.154;46898 B16896.136;42474 B16896.163;46604 B16896.137;43151 B1689\
    6.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-291913) 16777216, degreeTerms% "14688 1;14689 -\
    1;30560 -1;37329 -1;33603 -1;41270 -1;39258 -1;41663 -1;45204 -1;45816 -1;34034 -1;41927 -1;36\
    467 -1;42565 -1;45411 -1;46395 -1;45888 -1;46665 -1;37639 -1;42158 -1;42166 -1;46468 -1;42498 \
    -1;43149 -1;46637 -1;46898 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47377 -1;47383 -1;4\
    7475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14689 B16896.165;30560 B16896.173;37329 B16896.125;33603 B16896.168;41270 B16896.126;39258 B16\
    896.149;41663 B16896.127;45204 B16896.150;45816 B16896.128;34034 B16896.172;41927 B16896.129;3\
    6467 B16896.169;42565 B16896.130;45411 B16896.151;46395 B16896.131;45888 B16896.152;46665 B168\
    96.132;37639 B16896.161;42158 B16896.133;42166 B16896.162;46468 B16896.134;42498 B16896.153;43\
    149 B16896.135;46637 B16896.154;46898 B16896.136;42474 B16896.163;46604 B16896.137;43151 B1689\
    6.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-279613) 67108864, degreeTerms% "14695 1;14\
    701 -1;26318 -1;30026 -1;30068 -1;36284 -1;33454 -1;36288 -1;41357 -1;42506 -1;33585 -1;41\
    265 -1;36455 -1;42561 -1;45185 -1;45814 -1;45885 -1;46663 -1;37330 -1;41271 -1;41651 -1;45\
    818 -1;41953 -1;42571 -1;46398 -1;46668 -1;42134 -1;46452 -1;43130 -1;46885 -1;46642 -1;46\
    907 -1;47376 -1;47476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14701 B16896.165;26318 B16896.109;30026 B16896.110;30068 B16896.111;36284 B16896.112;33454 B16\
    896.113;36288 B16896.114;41357 B16896.115;42506 B16896.116;33585 B16896.117;41265 B16896.118;3\
    6455 B16896.119;42561 B16896.120;45185 B16896.121;45814 B16896.122;45885 B16896.123;46663 B168\
    96.124;37330 B16896.125;41271 B16896.126;41651 B16896.127;45818 B16896.128;41953 B16896.129;42\
    571 B16896.130;46398 B16896.131;46668 B16896.132;42134 B16896.133;46452 B16896.134;43130 B1689\
    6.135;46885 B16896.136;46642 B16896.137;46907 B16896.138;47376 B16896.139;47476 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (509157) 67108864, degreeTerms% "14695 1;14700 -\
    1;26323 -1;30026 -1;33460 -1;36284 -1;30077 -1;36288 -1;41365 -1;42506 -1;37332 -1;41265 -1;41\
    954 -1;42561 -1;41669 -1;45814 -1;46400 -1;46663 -1;33606 -1;41271 -1;45205 -1;45818 -1;36472 \
    -1;42571 -1;45892 -1;46668 -1;42164 -1;46452 -1;46630 -1;46885 -1;43157 -1;46907 -1;47387 -1;4\
    7476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14700 B16896.165;26323 B16896.166;30026 B16896.110;33460 B16896.142;36284 B16896.112;30077 B16\
    896.167;36288 B16896.114;41365 B16896.144;42506 B16896.116;37332 B16896.158;41265 B16896.118;4\
    1954 B16896.146;42561 B16896.120;41669 B16896.160;45814 B16896.122;46400 B16896.148;46663 B168\
    96.124;33606 B16896.168;41271 B16896.126;45205 B16896.150;45818 B16896.128;36472 B16896.169;42\
    571 B16896.130;45892 B16896.152;46668 B16896.132;42164 B16896.162;46452 B16896.134;46630 B1689\
    6.154;46885 B16896.136;43157 B16896.164;46907 B16896.138;47387 B16896.156;47476 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-155183) 33554432, degreeTerms% "14695 1;14\
    699 -1;27091 -1;30068 -1;33460 -1;36284 -1;38946 -1;41357 -1;41365 -1;42506 -1;34072 -1;36\
    455 -1;41954 -1;42561 -1;45432 -1;45885 -1;46400 -1;46663 -1;39253 -1;41651 -1;45205 -1;45\
    818 -1;45436 -1;46398 -1;45892 -1;46668 -1;42465 -1;43130 -1;46630 -1;46885 -1;47355 -1;47\
    376 -1;47387 -1;47476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14699 B16896.165;27091 B16896.141;30068 B16896.111;33460 B16896.142;36284 B16896.112;38946 B16\
    896.143;41357 B16896.115;41365 B16896.144;42506 B16896.116;34072 B16896.145;36455 B16896.119;4\
    1954 B16896.146;42561 B16896.120;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B168\
    96.124;39253 B16896.149;41651 B16896.127;45205 B16896.150;45818 B16896.128;45436 B16896.151;46\
    398 B16896.131;45892 B16896.152;46668 B16896.132;42465 B16896.174;43130 B16896.135;46630 B1689\
    6.154;46885 B16896.136;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (460117) 67108864, degreeTerms% "14695 1;14698 -\
    1;27095 -1;33454 -1;30077 -1;36288 -1;38946 -1;41357 -1;41365 -1;42506 -1;39242 -1;45185 -1;41\
    669 -1;45814 -1;45432 -1;45885 -1;46400 -1;46663 -1;34097 -1;41953 -1;36472 -1;42571 -1;45436 \
    -1;46398 -1;45892 -1;46668 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;47376 -1;47387 -1;4\
    7476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14698 B16896.165;27095 B16896.171;33454 B16896.113;30077 B16896.167;36288 B16896.114;38946 B16\
    896.143;41357 B16896.115;41365 B16896.144;42506 B16896.116;39242 B16896.159;45185 B16896.121;4\
    1669 B16896.160;45814 B16896.122;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B168\
    96.124;34097 B16896.172;41953 B16896.129;36472 B16896.169;42571 B16896.130;45436 B16896.151;46\
    398 B16896.131;45892 B16896.152;46668 B16896.132;42499 B16896.163;46642 B16896.137;43157 B1689\
    6.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-101317) 67108864, degreeTerms% "14695 1;14\
    697 -1;30523 -1;33585 -1;37332 -1;41265 -1;34072 -1;36455 -1;41954 -1;42561 -1;39242 -1;45\
    185 -1;41669 -1;45814 -1;45432 -1;45885 -1;46400 -1;46663 -1;37610 -1;42134 -1;42164 -1;46\
    452 -1;42465 -1;43130 -1;46630 -1;46885 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;47\
    376 -1;47387 -1;47476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14697 B16896.165;30523 B16896.157;33585 B16896.117;37332 B16896.158;41265 B16896.118;34072 B16\
    896.145;36455 B16896.119;41954 B16896.146;42561 B16896.120;39242 B16896.159;45185 B16896.121;4\
    1669 B16896.160;45814 B16896.122;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B168\
    96.124;37610 B16896.161;42134 B16896.133;42164 B16896.162;46452 B16896.134;42465 B16896.174;43\
    130 B16896.135;46630 B16896.154;46885 B16896.136;42499 B16896.163;46642 B16896.137;43157 B1689\
    6.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (4869) 33554432, degreeTerms% "14695 1;1469\
    6 -1;30563 -1;37330 -1;33606 -1;41271 -1;39253 -1;41651 -1;45205 -1;45818 -1;34097 -1;4195\
    3 -1;36472 -1;42571 -1;45436 -1;46398 -1;45892 -1;46668 -1;37610 -1;42134 -1;42164 -1;4645\
    2 -1;42465 -1;43130 -1;46630 -1;46885 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;4737\
    6 -1;47387 -1;47476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14696 B16896.165;30563 B16896.173;37330 B16896.125;33606 B16896.168;41271 B16896.126;39253 B16\
    896.149;41651 B16896.127;45205 B16896.150;45818 B16896.128;34097 B16896.172;41953 B16896.129;3\
    6472 B16896.169;42571 B16896.130;45436 B16896.151;46398 B16896.131;45892 B16896.152;46668 B168\
    96.132;37610 B16896.161;42134 B16896.133;42164 B16896.162;46452 B16896.134;42465 B16896.174;43\
    130 B16896.135;46630 B16896.154;46885 B16896.136;42499 B16896.163;46642 B16896.137;43157 B1689\
    6.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16944
end
end

/- ENReplay.Batches.Degree.B0265 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1122441) 67108864, degreeTerms% "14702 1;14\
    708 -1;26319 -1;30027 -1;30070 -1;36285 -1;33453 -1;36287 -1;41359 -1;42507 -1;33597 -1;41\
    267 -1;36465 -1;42564 -1;45197 -1;45815 -1;45887 -1;46664 -1;37317 -1;41269 -1;41639 -1;45\
    817 -1;41951 -1;42569 -1;46397 -1;46667 -1;42146 -1;46466 -1;43139 -1;46897 -1;46638 -1;46\
    903 -1;47378 -1;47477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14708 B16896.165;26319 B16896.109;30027 B16896.110;30070 B16896.111;36285 B16896.112;33453 B16\
    896.113;36287 B16896.114;41359 B16896.115;42507 B16896.116;33597 B16896.117;41267 B16896.118;3\
    6465 B16896.119;42564 B16896.120;45197 B16896.121;45815 B16896.122;45887 B16896.123;46664 B168\
    96.124;37317 B16896.125;41269 B16896.126;41639 B16896.127;45817 B16896.128;41951 B16896.129;42\
    569 B16896.130;46397 B16896.131;46667 B16896.132;42146 B16896.133;46466 B16896.134;43139 B1689\
    6.135;46897 B16896.136;46638 B16896.137;46903 B16896.138;47378 B16896.139;47477 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-275421) 16777216, degreeTerms% "14702 1;14707 -\
    1;26322 -1;30027 -1;33461 -1;36285 -1;30076 -1;36287 -1;41364 -1;42507 -1;37336 -1;41267 -1;41\
    956 -1;42564 -1;41671 -1;45815 -1;46401 -1;46664 -1;33600 -1;41269 -1;45202 -1;45817 -1;36470 \
    -1;42569 -1;45891 -1;46667 -1;42160 -1;46466 -1;46636 -1;46897 -1;43154 -1;46903 -1;47386 -1;4\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14707 B16896.165;26322 B16896.166;30027 B16896.110;33461 B16896.142;36285 B16896.112;30076 B16\
    896.167;36287 B16896.114;41364 B16896.144;42507 B16896.116;37336 B16896.158;41267 B16896.118;4\
    1956 B16896.146;42564 B16896.120;41671 B16896.160;45815 B16896.122;46401 B16896.148;46664 B168\
    96.124;33600 B16896.168;41269 B16896.126;45202 B16896.150;45817 B16896.128;36470 B16896.169;42\
    569 B16896.130;45891 B16896.152;46667 B16896.132;42160 B16896.162;46466 B16896.134;46636 B1689\
    6.154;46897 B16896.136;43154 B16896.164;46903 B16896.138;47386 B16896.156;47477 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-539185) 33554432, degreeTerms% "14702 1;14706 -\
    1;27093 -1;30070 -1;33461 -1;36285 -1;38947 -1;41359 -1;41364 -1;42507 -1;34095 -1;36465 -1;41\
    956 -1;42564 -1;45434 -1;45887 -1;46401 -1;46664 -1;39235 -1;41639 -1;45202 -1;45817 -1;45435 \
    -1;46397 -1;45891 -1;46667 -1;42495 -1;43139 -1;46636 -1;46897 -1;47357 -1;47378 -1;47386 -1;4\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14706 B16896.165;27093 B16896.141;30070 B16896.111;33461 B16896.142;36285 B16896.112;38947 B16\
    896.143;41359 B16896.115;41364 B16896.144;42507 B16896.116;34095 B16896.145;36465 B16896.119;4\
    1956 B16896.146;42564 B16896.120;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B168\
    96.124;39235 B16896.149;41639 B16896.127;45202 B16896.150;45817 B16896.128;45435 B16896.151;46\
    397 B16896.131;45891 B16896.152;46667 B16896.132;42495 B16896.153;43139 B16896.135;46636 B1689\
    6.154;46897 B16896.136;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-482909) 33554432, degreeTerms% "14702 1;14705 -\
    1;27094 -1;33453 -1;30076 -1;36287 -1;38947 -1;41359 -1;41364 -1;42507 -1;39259 -1;45197 -1;41\
    671 -1;45815 -1;45434 -1;45887 -1;46401 -1;46664 -1;34079 -1;41951 -1;36470 -1;42569 -1;45435 \
    -1;46397 -1;45891 -1;46667 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47378 -1;47386 -1;4\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14705 B16896.165;27094 B16896.171;33453 B16896.113;30076 B16896.167;36287 B16896.114;38947 B16\
    896.143;41359 B16896.115;41364 B16896.144;42507 B16896.116;39259 B16896.159;45197 B16896.121;4\
    1671 B16896.160;45815 B16896.122;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B168\
    96.124;34079 B16896.172;41951 B16896.129;36470 B16896.169;42569 B16896.130;45435 B16896.151;46\
    397 B16896.131;45891 B16896.152;46667 B16896.132;42476 B16896.176;46638 B16896.137;43154 B1689\
    6.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1206223) 67108864, degreeTerms% "14702 1;14\
    704 -1;30558 -1;33597 -1;37336 -1;41267 -1;34095 -1;36465 -1;41956 -1;42564 -1;39259 -1;45\
    197 -1;41671 -1;45815 -1;45434 -1;45887 -1;46401 -1;46664 -1;37620 -1;42146 -1;42160 -1;46\
    466 -1;42495 -1;43139 -1;46636 -1;46897 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47\
    378 -1;47386 -1;47477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14704 B16896.165;30558 B16896.157;33597 B16896.117;37336 B16896.158;41267 B16896.118;34095 B16\
    896.145;36465 B16896.119;41956 B16896.146;42564 B16896.120;39259 B16896.159;45197 B16896.121;4\
    1671 B16896.160;45815 B16896.122;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B168\
    96.124;37620 B16896.177;42146 B16896.133;42160 B16896.162;46466 B16896.134;42495 B16896.153;43\
    139 B16896.135;46636 B16896.154;46897 B16896.136;42476 B16896.176;46638 B16896.137;43154 B1689\
    6.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-804927) 67108864, degreeTerms% "14702 1;14703 -\
    1;30533 -1;37317 -1;33600 -1;41269 -1;39235 -1;41639 -1;45202 -1;45817 -1;34079 -1;41951 -1;36\
    470 -1;42569 -1;45435 -1;46397 -1;45891 -1;46667 -1;37620 -1;42146 -1;42160 -1;46466 -1;42495 \
    -1;43139 -1;46636 -1;46897 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47378 -1;47386 -1;4\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14703 B16896.165;30533 B16896.173;37317 B16896.125;33600 B16896.168;41269 B16896.126;39235 B16\
    896.149;41639 B16896.127;45202 B16896.150;45817 B16896.128;34079 B16896.172;41951 B16896.129;3\
    6470 B16896.169;42569 B16896.130;45435 B16896.151;46397 B16896.131;45891 B16896.152;46667 B168\
    96.132;37620 B16896.177;42146 B16896.133;42160 B16896.162;46466 B16896.134;42495 B16896.153;43\
    139 B16896.135;46636 B16896.154;46897 B16896.136;42476 B16896.176;46638 B16896.137;43154 B1689\
    6.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-554983) 33554432, degreeTerms% "14709 1;14712 -\
    1;26324 -1;30029 -1;30073 -1;36289 -2;33456 -1;41361 -1;42508 -1;33605 -1;41275 -2;36469 -1;42\
    567 -2;45200 -1;45819 -2;45889 -1;46670 -2;37337 -1;41667 -1;41934 -1;46402 -1;42167 -1;46471 \
    -1;43153 -1;46902 -2;46624 -1;47384 -1;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14712 B16896.108;26324 B16896.109;30029 B16896.110;30073 B16896.111;36289 B16896.112;33456 B16\
    896.113;36289 B16896.114;41361 B16896.115;42508 B16896.116;33605 B16896.117;41275 B16896.118;3\
    6469 B16896.119;42567 B16896.120;45200 B16896.121;45819 B16896.122;45889 B16896.123;46670 B168\
    96.124;37337 B16896.125;41275 B16896.126;41667 B16896.127;45819 B16896.128;41934 B16896.129;42\
    567 B16896.130;46402 B16896.131;46670 B16896.132;42167 B16896.133;46471 B16896.134;43153 B1689\
    6.135;46902 B16896.136;46624 B16896.137;46902 B16896.138;47384 B16896.139;47478 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-554983) 33554432, degreeTerms% "14709 1;14712 -\
    1;26324 -1;30029 -1;33456 -1;36289 -2;30073 -1;41361 -1;42508 -1;37337 -1;41275 -2;41934 -1;42\
    567 -2;41667 -1;45819 -2;46402 -1;46670 -2;33605 -1;45200 -1;36469 -1;45889 -1;42167 -1;46471 \
    -1;46624 -1;46902 -2;43153 -1;47384 -1;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14712 B16896.108;26324 B16896.109;30029 B16896.110;30073 B16896.111;36289 B16896.112;33456 B16\
    896.113;36289 B16896.114;41361 B16896.115;42508 B16896.116;33605 B16896.117;41275 B16896.118;3\
    6469 B16896.119;42567 B16896.120;45200 B16896.121;45819 B16896.122;45889 B16896.123;46670 B168\
    96.124;37337 B16896.125;41275 B16896.126;41667 B16896.127;45819 B16896.128;41934 B16896.129;42\
    567 B16896.130;46402 B16896.131;46670 B16896.132;42167 B16896.133;46471 B16896.134;43153 B1689\
    6.135;46902 B16896.136;46624 B16896.137;46902 B16896.138;47384 B16896.139;47478 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-357143) 33554432, degreeTerms% "14709 1;14711 -\
    1;27066 -1;30073 -1;33456 -1;36289 -1;38915 -1;41361 -2;42508 -1;34055 -1;36469 -1;41934 -1;42\
    567 -1;45417 -2;45889 -2;46402 -2;46670 -2;39218 -1;41667 -1;45200 -1;45819 -1;42490 -1;43153 \
    -1;46624 -1;46902 -1;47360 -1;47384 -2;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14711 B16896.108;27066 B16896.141;30073 B16896.111;33456 B16896.142;36289 B16896.112;38915 B16\
    896.143;41361 B16896.115;41361 B16896.144;42508 B16896.116;34055 B16896.145;36469 B16896.119;4\
    1934 B16896.146;42567 B16896.120;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B168\
    96.124;39218 B16896.149;41667 B16896.127;45200 B16896.150;45819 B16896.128;45417 B16896.179;46\
    402 B16896.131;45889 B16896.152;46670 B16896.132;42490 B16896.153;43153 B16896.135;46624 B1689\
    6.154;46902 B16896.136;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-357143) 33554432, degreeTerms% "14709 1;14711 -\
    1;27066 -1;33456 -1;30073 -1;36289 -1;38915 -1;41361 -2;42508 -1;39218 -1;45200 -1;41667 -1;45\
    819 -1;45417 -2;45889 -2;46402 -2;46670 -2;34055 -1;41934 -1;36469 -1;42567 -1;42490 -1;46624 \
    -1;43153 -1;46902 -1;47360 -1;47384 -2;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14711 B16896.108;27066 B16896.141;30073 B16896.111;33456 B16896.142;36289 B16896.112;38915 B16\
    896.143;41361 B16896.115;41361 B16896.144;42508 B16896.116;34055 B16896.145;36469 B16896.119;4\
    1934 B16896.146;42567 B16896.120;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B168\
    96.124;39218 B16896.149;41667 B16896.127;45200 B16896.150;45819 B16896.128;45417 B16896.179;46\
    402 B16896.131;45889 B16896.152;46670 B16896.132;42490 B16896.153;43153 B16896.135;46624 B1689\
    6.154;46902 B16896.136;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-456721) 33554432, degreeTerms% "14709 1;14710 \
    -1;30562 -1;33605 -1;37337 -1;41275 -1;34055 -1;36469 -1;41934 -1;42567 -1;39218 -1;45200 -1;4\
    1667 -1;45819 -1;45417 -1;45889 -1;46402 -1;46670 -1;37640 -1;42167 -2;46471 -1;42490 -2;4315\
    3 -2;46624 -2;46902 -2;47360 -1;47384 -2;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14710 B16896.108;30562 B16896.157;33605 B16896.117;37337 B16896.158;41275 B16896.118;34055 B16\
    896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;39218 B16896.159;45200 B16896.121;4\
    1667 B16896.160;45819 B16896.122;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B168\
    96.124;37640 B16896.161;42167 B16896.133;42167 B16896.162;46471 B16896.134;42490 B16896.153;43\
    153 B16896.135;46624 B16896.154;46902 B16896.136;42490 B16896.163;46624 B16896.137;43153 B1689\
    6.164;46902 B16896.138;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-456721) 33554432, degreeTerms% "14709 1;14710 \
    -1;30562 -1;37337 -1;33605 -1;41275 -1;39218 -1;41667 -1;45200 -1;45819 -1;34055 -1;41934 -1;3\
    6469 -1;42567 -1;45417 -1;46402 -1;45889 -1;46670 -1;37640 -1;42167 -2;46471 -1;42490 -2;4315\
    3 -2;46624 -2;46902 -2;47360 -1;47384 -2;47478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14710 B16896.108;30562 B16896.157;33605 B16896.117;37337 B16896.158;41275 B16896.118;34055 B16\
    896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;39218 B16896.159;45200 B16896.121;4\
    1667 B16896.160;45819 B16896.122;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B168\
    96.124;37640 B16896.161;42167 B16896.133;42167 B16896.162;46471 B16896.134;42490 B16896.153;43\
    153 B16896.135;46624 B16896.154;46902 B16896.136;42490 B16896.163;46624 B16896.137;43153 B1689\
    6.164;46902 B16896.138;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-760531) 67108864, degreeTerms% "14713 1;14\
    719 -1;26325 -1;30030 -1;30074 -1;36290 -1;33462 -1;36291 -1;41363 -1;42510 -1;33604 -1;41\
    276 -1;36468 -1;42568 -1;45206 -1;45820 -1;45890 -1;46671 -1;37333 -1;41273 -1;41665 -1;45\
    821 -1;41957 -1;42573 -1;46406 -1;46674 -1;42163 -1;46470 -1;43150 -1;46901 -1;46640 -1;46\
    905 -1;47385 -1;47479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14719 B16896.165;26325 B16896.109;30030 B16896.110;30074 B16896.111;36290 B16896.112;33462 B16\
    896.113;36291 B16896.114;41363 B16896.115;42510 B16896.116;33604 B16896.117;41276 B16896.118;3\
    6468 B16896.119;42568 B16896.120;45206 B16896.121;45820 B16896.122;45890 B16896.123;46671 B168\
    96.124;37333 B16896.125;41273 B16896.126;41665 B16896.127;45821 B16896.128;41957 B16896.129;42\
    573 B16896.130;46406 B16896.131;46674 B16896.132;42163 B16896.133;46470 B16896.180;43150 B1689\
    6.135;46901 B16896.136;46640 B16896.137;46905 B16896.138;47385 B16896.139;47479 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-285599) 16777216, degreeTerms% "14713 1;14\
    718 -1;26326 -1;30030 -1;33457 -1;36290 -1;30078 -1;36291 -1;41366 -1;42510 -1;37338 -1;41\
    276 -1;41942 -1;42568 -1;41672 -1;45820 -1;46404 -1;46671 -1;33601 -1;41273 -1;45199 -1;45\
    821 -1;36471 -1;42573 -1;45893 -1;46674 -1;42161 -1;46470 -1;46616 -1;46901 -1;43156 -1;46\
    905 -1;47388 -1;47479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14718 B16896.165;26326 B16896.166;30030 B16896.110;33457 B16896.142;36290 B16896.112;30078 B16\
    896.167;36291 B16896.114;41366 B16896.144;42510 B16896.116;37338 B16896.158;41276 B16896.118;4\
    1942 B16896.181;42568 B16896.120;41672 B16896.160;45820 B16896.122;46404 B16896.148;46671 B168\
    96.124;33601 B16896.168;41273 B16896.126;45199 B16896.150;45821 B16896.128;36471 B16896.169;42\
    573 B16896.130;45893 B16896.152;46674 B16896.132;42161 B16896.162;46470 B16896.180;46616 B1689\
    6.182;46901 B16896.136;43156 B16896.164;46905 B16896.138;47388 B16896.156;47479 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1023811) 67108864, degreeTerms% "14713 1;1\
    4717 -1;27075 -1;30074 -1;33457 -1;36290 -1;38933 -1;41363 -1;41366 -1;42510 -1;34045 -1;3\
    6468 -1;41942 -1;42568 -1;45428 -1;45890 -1;46404 -1;46671 -1;39197 -1;41665 -1;45199 -1;4\
    5821 -1;45437 -1;46406 -1;45893 -1;46674 -1;42463 -1;43150 -1;46616 -1;46901 -1;47361 -1;4\
    7385 -1;47388 -1;47479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14717 B16896.165;27075 B16896.141;30074 B16896.111;33457 B16896.142;36290 B16896.112;38933 B16\
    896.143;41363 B16896.115;41366 B16896.144;42510 B16896.116;34045 B16896.145;36468 B16896.119;4\
    1942 B16896.181;42568 B16896.120;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B168\
    96.124;39197 B16896.149;41665 B16896.127;45199 B16896.150;45821 B16896.128;45437 B16896.151;46\
    406 B16896.131;45893 B16896.152;46674 B16896.132;42463 B16896.153;43150 B16896.135;46616 B1689\
    6.182;46901 B16896.136;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-32783) 2097152, degreeTerms% "14713 1;1471\
    6 -1;27096 -1;33462 -1;30078 -1;36291 -1;38933 -1;41363 -1;41366 -1;42510 -1;39260 -1;4520\
    6 -1;41672 -1;45820 -1;45428 -1;45890 -1;46404 -1;46671 -1;34085 -1;41957 -1;36471 -1;4257\
    3 -1;45437 -1;46406 -1;45893 -1;46674 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;4738\
    5 -1;47388 -1;47479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14716 B16896.165;27096 B16896.171;33462 B16896.113;30078 B16896.167;36291 B16896.114;38933 B16\
    896.143;41363 B16896.115;41366 B16896.144;42510 B16896.116;39260 B16896.159;45206 B16896.121;4\
    1672 B16896.160;45820 B16896.122;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B168\
    96.124;34085 B16896.172;41957 B16896.129;36471 B16896.169;42573 B16896.130;45437 B16896.151;46\
    406 B16896.131;45893 B16896.152;46674 B16896.132;42485 B16896.176;46640 B16896.137;43156 B1689\
    6.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1010463) 67108864, degreeTerms% "14713 1;14\
    715 -1;30561 -1;33604 -1;37338 -1;41276 -1;34045 -1;36468 -1;41942 -1;42568 -1;39260 -1;45\
    206 -1;41672 -1;45820 -1;45428 -1;45890 -1;46404 -1;46671 -1;37628 -1;42163 -1;42161 -1;46\
    470 -1;42463 -1;43150 -1;46616 -1;46901 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;47\
    385 -1;47388 -1;47479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14715 B16896.165;30561 B16896.157;33604 B16896.117;37338 B16896.158;41276 B16896.118;34045 B16\
    896.145;36468 B16896.119;41942 B16896.181;42568 B16896.120;39260 B16896.159;45206 B16896.121;4\
    1672 B16896.160;45820 B16896.122;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B168\
    96.124;37628 B16896.177;42163 B16896.133;42161 B16896.162;46470 B16896.180;42463 B16896.153;43\
    150 B16896.135;46616 B16896.182;46901 B16896.136;42485 B16896.176;46640 B16896.137;43156 B1689\
    6.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-872191) 67108864, degreeTerms% "14713 1;14714 -\
    1;30542 -1;37333 -1;33601 -1;41273 -1;39197 -1;41665 -1;45199 -1;45821 -1;34085 -1;41957 -1;36\
    471 -1;42573 -1;45437 -1;46406 -1;45893 -1;46674 -1;37628 -1;42163 -1;42161 -1;46470 -1;42463 \
    -1;43150 -1;46616 -1;46901 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;47385 -1;47388 -1;4\
    7479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14714 B16896.165;30542 B16896.173;37333 B16896.125;33601 B16896.168;41273 B16896.126;39197 B16\
    896.149;41665 B16896.127;45199 B16896.150;45821 B16896.128;34085 B16896.172;41957 B16896.129;3\
    6471 B16896.169;42573 B16896.130;45437 B16896.151;46406 B16896.131;45893 B16896.152;46674 B168\
    96.132;37628 B16896.177;42163 B16896.133;42161 B16896.162;46470 B16896.180;42463 B16896.153;43\
    150 B16896.135;46616 B16896.182;46901 B16896.136;42485 B16896.176;46640 B16896.137;43156 B1689\
    6.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-248835) 16777216, degreeTerms% "14720 1;14726 -\
    1;26327 -1;30031 -1;30090 -1;36292 -1;33440 -1;36319 -1;41355 -1;42511 -1;33617 -1;41289 -1;36\
    481 -1;42599 -1;45171 -1;45823 -1;45905 -1;46689 -1;37339 -1;41327 -1;41673 -1;45853 -1;41924 \
    -1;42620 -1;46394 -1;46725 -1;42168 -1;46492 -1;43159 -1;46918 -1;46600 -1;46926 -1;47401 -1;4\
    7480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14726 B16896.165;26327 B16896.109;30031 B16896.110;30090 B16896.111;36292 B16896.112;33440 B16\
    896.113;36319 B16896.114;41355 B16896.184;42511 B16896.116;33617 B16896.117;41289 B16896.118;3\
    6481 B16896.119;42599 B16896.120;45171 B16896.121;45823 B16896.122;45905 B16896.123;46689 B168\
    96.124;37339 B16896.125;41327 B16896.126;41673 B16896.127;45853 B16896.128;41924 B16896.129;42\
    620 B16896.130;46394 B16896.185;46725 B16896.132;42168 B16896.133;46492 B16896.134;43159 B1689\
    6.135;46918 B16896.136;46600 B16896.137;46926 B16896.138;47401 B16896.139;47480 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2686061) 67108864, degreeTerms% "14720 1;14\
    725 -1;26361 -1;30031 -1;33508 -1;36292 -1;30117 -1;36319 -1;41384 -1;42511 -1;37384 -1;41\
    289 -1;41969 -1;42599 -1;41700 -1;45823 -1;46426 -1;46689 -1;33652 -1;41327 -1;45256 -1;45\
    853 -1;36491 -1;42620 -1;45925 -1;46725 -1;42220 -1;46492 -1;46651 -1;46918 -1;43172 -1;46\
    926 -1;47419 -1;47480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14725 B16896.165;26361 B16896.166;30031 B16896.110;33508 B16896.142;36292 B16896.112;30117 B16\
    896.167;36319 B16896.114;41384 B16896.144;42511 B16896.116;37384 B16896.158;41289 B16896.118;4\
    1969 B16896.146;42599 B16896.120;41700 B16896.160;45823 B16896.122;46426 B16896.148;46689 B168\
    96.124;33652 B16896.168;41327 B16896.126;45256 B16896.150;45853 B16896.128;36491 B16896.169;42\
    620 B16896.130;45925 B16896.152;46725 B16896.132;42220 B16896.162;46492 B16896.134;46651 B1689\
    6.154;46918 B16896.136;43172 B16896.164;46926 B16896.138;47419 B16896.156;47480 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1204131) 67108864, degreeTerms% "14720 1;14\
    724 -1;27103 -1;30090 -1;33508 -1;36292 -1;38918 -1;41355 -1;41384 -1;42511 -1;34101 -1;36\
    481 -1;41969 -1;42599 -1;45444 -1;45905 -1;46426 -1;46689 -1;39261 -1;41673 -1;45256 -1;45\
    853 -1;45407 -1;46394 -1;45925 -1;46725 -1;42501 -1;43159 -1;46651 -1;46918 -1;47362 -1;47\
    401 -1;47419 -1;47480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14724 B16896.165;27103 B16896.141;30090 B16896.111;33508 B16896.142;36292 B16896.112;38918 B16\
    896.170;41355 B16896.184;41384 B16896.144;42511 B16896.116;34101 B16896.145;36481 B16896.119;4\
    1969 B16896.146;42599 B16896.120;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B168\
    96.124;39261 B16896.149;41673 B16896.127;45256 B16896.150;45853 B16896.128;45407 B16896.151;46\
    394 B16896.185;45925 B16896.152;46725 B16896.132;42501 B16896.153;43159 B16896.135;46651 B1689\
    6.154;46918 B16896.136;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-817359) 67108864, degreeTerms% "14720 1;14723 -\
    1;27052 -1;33440 -1;30117 -1;36319 -1;38918 -1;41355 -1;41384 -1;42511 -1;39201 -1;45171 -1;41\
    700 -1;45823 -1;45444 -1;45905 -1;46426 -1;46689 -1;34026 -1;41924 -1;36491 -1;42620 -1;45407 \
    -1;46394 -1;45925 -1;46725 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;47401 -1;47419 -1;4\
    7480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14723 B16896.165;27052 B16896.171;33440 B16896.113;30117 B16896.167;36319 B16896.114;38918 B16\
    896.170;41355 B16896.184;41384 B16896.144;42511 B16896.116;39201 B16896.159;45171 B16896.121;4\
    1700 B16896.160;45823 B16896.122;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B168\
    96.124;34026 B16896.172;41924 B16896.129;36491 B16896.169;42620 B16896.130;45407 B16896.151;46\
    394 B16896.185;45925 B16896.152;46725 B16896.132;42467 B16896.163;46600 B16896.137;43172 B1689\
    6.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-139341) 8388608, degreeTerms% "14720 1;1472\
    2 -1;30570 -1;33617 -1;37384 -1;41289 -1;34101 -1;36481 -1;41969 -1;42599 -1;39201 -1;4517\
    1 -1;41700 -1;45823 -1;45444 -1;45905 -1;46426 -1;46689 -1;37641 -1;42168 -1;42220 -1;4649\
    2 -1;42501 -1;43159 -1;46651 -1;46918 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;4740\
    1 -1;47419 -1;47480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14722 B16896.165;30570 B16896.157;33617 B16896.117;37384 B16896.158;41289 B16896.118;34101 B16\
    896.145;36481 B16896.119;41969 B16896.146;42599 B16896.120;39201 B16896.159;45171 B16896.121;4\
    1700 B16896.160;45823 B16896.122;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B168\
    96.124;37641 B16896.161;42168 B16896.133;42220 B16896.162;46492 B16896.134;42501 B16896.153;43\
    159 B16896.135;46651 B16896.154;46918 B16896.136;42467 B16896.163;46600 B16896.137;43172 B1689\
    6.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1250283) 67108864, degreeTerms% "14720 1;14\
    721 -1;30575 -1;37339 -1;33652 -1;41327 -1;39261 -1;41673 -1;45256 -1;45853 -1;34026 -1;41\
    924 -1;36491 -1;42620 -1;45407 -1;46394 -1;45925 -1;46725 -1;37641 -1;42168 -1;42220 -1;46\
    492 -1;42501 -1;43159 -1;46651 -1;46918 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;47\
    401 -1;47419 -1;47480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14721 B16896.165;30575 B16896.173;37339 B16896.125;33652 B16896.168;41327 B16896.126;39261 B16\
    896.149;41673 B16896.127;45256 B16896.150;45853 B16896.128;34026 B16896.172;41924 B16896.129;3\
    6491 B16896.169;42620 B16896.130;45407 B16896.151;46394 B16896.185;45925 B16896.152;46725 B168\
    96.132;37641 B16896.161;42168 B16896.133;42220 B16896.162;46492 B16896.134;42501 B16896.153;43\
    159 B16896.135;46651 B16896.154;46918 B16896.136;42467 B16896.163;46600 B16896.137;43172 B1689\
    6.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-173135) 67108864, degreeTerms% "14727 1;14733 -\
    1;26328 -1;30032 -1;30080 -1;36293 -1;33443 -1;36321 -1;41357 -1;42513 -1;33587 -1;41278 -1;36\
    457 -1;42576 -1;45172 -1;45824 -1;45896 -1;46690 -1;37340 -1;41328 -1;41652 -1;45855 -1;41928 \
    -1;42626 -1;46398 -1;46728 -1;42135 -1;46455 -1;43131 -1;46887 -1;46607 -1;46934 -1;47390 -1;4\
    7481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14733 B16896.165;26328 B16896.109;30032 B16896.110;30080 B16896.111;36293 B16896.112;33443 B16\
    896.113;36321 B16896.114;41357 B16896.184;42513 B16896.116;33587 B16896.117;41278 B16896.118;3\
    6457 B16896.119;42576 B16896.120;45172 B16896.121;45824 B16896.122;45896 B16896.123;46690 B168\
    96.124;37340 B16896.125;41328 B16896.126;41652 B16896.127;45855 B16896.128;41928 B16896.187;42\
    626 B16896.130;46398 B16896.185;46728 B16896.132;42135 B16896.133;46455 B16896.134;43131 B1689\
    6.135;46887 B16896.136;46607 B16896.188;46934 B16896.138;47390 B16896.139;47481 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-976855) 67108864, degreeTerms% "14727 1;14732 -\
    1;26363 -1;30032 -1;33509 -1;36293 -1;30122 -1;36321 -1;41389 -1;42513 -1;37369 -1;41278 -1;41\
    967 -1;42576 -1;41703 -1;45824 -1;46427 -1;46690 -1;33655 -1;41328 -1;45257 -1;45855 -1;36496 \
    -1;42626 -1;45929 -1;46728 -1;42215 -1;46455 -1;46632 -1;46887 -1;43178 -1;46934 -1;47421 -1;4\
    7481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14732 B16896.165;26363 B16896.166;30032 B16896.110;33509 B16896.142;36293 B16896.112;30122 B16\
    896.167;36321 B16896.114;41389 B16896.144;42513 B16896.116;37369 B16896.158;41278 B16896.118;4\
    1967 B16896.146;42576 B16896.120;41703 B16896.160;45824 B16896.122;46427 B16896.148;46690 B168\
    96.124;33655 B16896.168;41328 B16896.126;45257 B16896.150;45855 B16896.128;36496 B16896.169;42\
    626 B16896.130;45929 B16896.152;46728 B16896.132;42215 B16896.162;46455 B16896.134;46632 B1689\
    6.154;46887 B16896.136;43178 B16896.164;46934 B16896.138;47421 B16896.189;47481 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-174043) 8388608, degreeTerms% "14727 1;14731 -\
    1;27098 -1;30080 -1;33509 -1;36293 -1;38928 -1;41357 -1;41389 -1;42513 -1;34074 -1;36457 -1;41\
    967 -1;42576 -1;45441 -1;45896 -1;46427 -1;46690 -1;39254 -1;41652 -1;45257 -1;45855 -1;45416 \
    -1;46398 -1;45929 -1;46728 -1;42466 -1;43131 -1;46632 -1;46887 -1;47357 -1;47390 -1;47421 -1;4\
    7481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14731 B16896.165;27098 B16896.141;30080 B16896.111;33509 B16896.142;36293 B16896.112;38928 B16\
    896.170;41357 B16896.184;41389 B16896.144;42513 B16896.116;34074 B16896.145;36457 B16896.119;4\
    1967 B16896.146;42576 B16896.120;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B168\
    96.124;39254 B16896.149;41652 B16896.127;45257 B16896.150;45855 B16896.128;45416 B16896.151;46\
    398 B16896.185;45929 B16896.152;46728 B16896.132;42466 B16896.174;43131 B16896.135;46632 B1689\
    6.154;46887 B16896.136;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-319271) 67108864, degreeTerms% "14727 1;14\
    730 -1;27061 -1;33443 -1;30122 -1;36321 -1;38928 -1;41357 -1;41389 -1;42513 -1;39205 -1;45\
    172 -1;41703 -1;45824 -1;45441 -1;45896 -1;46427 -1;46690 -1;34037 -1;41928 -1;36496 -1;42\
    626 -1;45416 -1;46398 -1;45929 -1;46728 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47\
    390 -1;47421 -1;47481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14730 B16896.165;27061 B16896.171;33443 B16896.113;30122 B16896.167;36321 B16896.114;38928 B16\
    896.170;41357 B16896.184;41389 B16896.144;42513 B16896.116;39205 B16896.159;45172 B16896.121;4\
    1703 B16896.160;45824 B16896.122;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B168\
    96.124;34037 B16896.172;41928 B16896.187;36496 B16896.169;42626 B16896.130;45416 B16896.151;46\
    398 B16896.185;45929 B16896.152;46728 B16896.132;42476 B16896.163;46607 B16896.188;43178 B1689\
    6.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-426643) 33554432, degreeTerms% "14727 1;14\
    729 -1;30525 -1;33587 -1;37369 -1;41278 -1;34074 -1;36457 -1;41967 -1;42576 -1;39205 -1;45\
    172 -1;41703 -1;45824 -1;45441 -1;45896 -1;46427 -1;46690 -1;37611 -1;42135 -1;42215 -1;46\
    455 -1;42466 -1;43131 -1;46632 -1;46887 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47\
    390 -1;47421 -1;47481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14729 B16896.165;30525 B16896.157;33587 B16896.117;37369 B16896.158;41278 B16896.118;34074 B16\
    896.145;36457 B16896.119;41967 B16896.146;42576 B16896.120;39205 B16896.159;45172 B16896.121;4\
    1703 B16896.160;45824 B16896.122;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B168\
    96.124;37611 B16896.161;42135 B16896.133;42215 B16896.162;46455 B16896.134;42466 B16896.174;43\
    131 B16896.135;46632 B16896.154;46887 B16896.136;42476 B16896.163;46607 B16896.188;43178 B1689\
    6.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-440539) 33554432, degreeTerms% "14727 1;14\
    728 -1;30578 -1;37340 -1;33655 -1;41328 -1;39254 -1;41652 -1;45257 -1;45855 -1;34037 -1;41\
    928 -1;36496 -1;42626 -1;45416 -1;46398 -1;45929 -1;46728 -1;37611 -1;42135 -1;42215 -1;46\
    455 -1;42466 -1;43131 -1;46632 -1;46887 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47\
    390 -1;47421 -1;47481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14728 B16896.165;30578 B16896.173;37340 B16896.125;33655 B16896.168;41328 B16896.126;39254 B16\
    896.149;41652 B16896.127;45257 B16896.150;45855 B16896.128;34037 B16896.172;41928 B16896.187;3\
    6496 B16896.169;42626 B16896.130;45416 B16896.151;46398 B16896.185;45929 B16896.152;46728 B168\
    96.132;37611 B16896.161;42135 B16896.133;42215 B16896.162;46455 B16896.134;42466 B16896.174;43\
    131 B16896.135;46632 B16896.154;46887 B16896.136;42476 B16896.163;46607 B16896.188;43178 B1689\
    6.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-724491) 67108864, degreeTerms% "14734 1;14\
    740 -1;26329 -1;30033 -1;30091 -1;36294 -1;33442 -1;36320 -1;41358 -1;42514 -1;33608 -1;41\
    290 -1;36474 -1;42600 -1;45174 -1;45825 -1;45907 -1;46691 -1;37318 -1;41320 -1;41640 -1;45\
    854 -1;41927 -1;42624 -1;46396 -1;46727 -1;42147 -1;46474 -1;43140 -1;46910 -1;46604 -1;46\
    930 -1;47402 -1;47482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14740 B16896.165;26329 B16896.109;30033 B16896.110;30091 B16896.111;36294 B16896.112;33442 B16\
    896.113;36320 B16896.114;41358 B16896.184;42514 B16896.116;33608 B16896.117;41290 B16896.118;3\
    6474 B16896.119;42600 B16896.120;45174 B16896.121;45825 B16896.122;45907 B16896.123;46691 B168\
    96.124;37318 B16896.125;41320 B16896.126;41640 B16896.127;45854 B16896.128;41927 B16896.187;42\
    624 B16896.130;46396 B16896.185;46727 B16896.132;42147 B16896.133;46474 B16896.134;43140 B1689\
    6.135;46910 B16896.136;46604 B16896.188;46930 B16896.138;47402 B16896.139;47482 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-110551) 8388608, degreeTerms% "14734 1;14739 -\
    1;26362 -1;30033 -1;33510 -1;36294 -1;30121 -1;36320 -1;41388 -1;42514 -1;37385 -1;41290 -1;41\
    970 -1;42600 -1;41705 -1;45825 -1;46428 -1;46691 -1;33637 -1;41320 -1;45249 -1;45854 -1;36494 \
    -1;42624 -1;45928 -1;46727 -1;42193 -1;46474 -1;46645 -1;46910 -1;43175 -1;46930 -1;47420 -1;4\
    7482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14739 B16896.165;26362 B16896.166;30033 B16896.110;33510 B16896.142;36294 B16896.112;30121 B16\
    896.167;36320 B16896.114;41388 B16896.144;42514 B16896.116;37385 B16896.158;41290 B16896.118;4\
    1970 B16896.146;42600 B16896.120;41705 B16896.160;45825 B16896.122;46428 B16896.148;46691 B168\
    96.124;33637 B16896.168;41320 B16896.126;45249 B16896.150;45854 B16896.128;36494 B16896.169;42\
    624 B16896.130;45928 B16896.152;46727 B16896.132;42193 B16896.162;46474 B16896.134;46645 B1689\
    6.154;46910 B16896.136;43175 B16896.164;46930 B16896.138;47420 B16896.189;47482 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-499905) 33554432, degreeTerms% "14734 1;14738 -\
    1;27104 -1;30091 -1;33510 -1;36294 -1;38927 -1;41358 -1;41388 -1;42514 -1;34099 -1;36474 -1;41\
    970 -1;42600 -1;45445 -1;45907 -1;46428 -1;46691 -1;39236 -1;41640 -1;45249 -1;45854 -1;45415 \
    -1;46396 -1;45928 -1;46727 -1;42496 -1;43140 -1;46645 -1;46910 -1;47363 -1;47402 -1;47420 -1;4\
    7482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14738 B16896.165;27104 B16896.141;30091 B16896.111;33510 B16896.142;36294 B16896.112;38927 B16\
    896.170;41358 B16896.184;41388 B16896.144;42514 B16896.116;34099 B16896.145;36474 B16896.119;4\
    1970 B16896.146;42600 B16896.120;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B168\
    96.124;39236 B16896.149;41640 B16896.127;45249 B16896.150;45854 B16896.128;45415 B16896.151;46\
    396 B16896.185;45928 B16896.152;46727 B16896.132;42496 B16896.153;43140 B16896.135;46645 B1689\
    6.154;46910 B16896.136;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-800365) 67108864, degreeTerms% "14734 1;14737 -\
    1;27060 -1;33442 -1;30121 -1;36320 -1;38927 -1;41358 -1;41388 -1;42514 -1;39210 -1;45174 -1;41\
    705 -1;45825 -1;45445 -1;45907 -1;46428 -1;46691 -1;34031 -1;41927 -1;36494 -1;42624 -1;45415 \
    -1;46396 -1;45928 -1;46727 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;47402 -1;47420 -1;4\
    7482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14737 B16896.165;27060 B16896.171;33442 B16896.113;30121 B16896.167;36320 B16896.114;38927 B16\
    896.170;41358 B16896.184;41388 B16896.144;42514 B16896.116;39210 B16896.159;45174 B16896.121;4\
    1705 B16896.160;45825 B16896.122;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B168\
    96.124;34031 B16896.172;41927 B16896.187;36494 B16896.169;42624 B16896.130;45415 B16896.151;46\
    396 B16896.185;45928 B16896.152;46727 B16896.132;42470 B16896.163;46604 B16896.188;43175 B1689\
    6.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-210975) 16777216, degreeTerms% "14734 1;14736 -\
    1;30565 -1;33608 -1;37385 -1;41290 -1;34099 -1;36474 -1;41970 -1;42600 -1;39210 -1;45174 -1;41\
    705 -1;45825 -1;45445 -1;45907 -1;46428 -1;46691 -1;37622 -1;42147 -1;42193 -1;46474 -1;42496 \
    -1;43140 -1;46645 -1;46910 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;47402 -1;47420 -1;4\
    7482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14736 B16896.165;30565 B16896.157;33608 B16896.117;37385 B16896.158;41290 B16896.118;34099 B16\
    896.145;36474 B16896.119;41970 B16896.146;42600 B16896.120;39210 B16896.159;45174 B16896.121;4\
    1705 B16896.160;45825 B16896.122;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B168\
    96.124;37622 B16896.177;42147 B16896.133;42193 B16896.162;46474 B16896.134;42496 B16896.153;43\
    140 B16896.135;46645 B16896.154;46910 B16896.136;42470 B16896.163;46604 B16896.188;43175 B1689\
    6.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-67873) 8388608, degreeTerms% "14734 1;1473\
    5 -1;30536 -1;37318 -1;33637 -1;41320 -1;39236 -1;41640 -1;45249 -1;45854 -1;34031 -1;4192\
    7 -1;36494 -1;42624 -1;45415 -1;46396 -1;45928 -1;46727 -1;37622 -1;42147 -1;42193 -1;4647\
    4 -1;42496 -1;43140 -1;46645 -1;46910 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;4740\
    2 -1;47420 -1;47482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14735 B16896.165;30536 B16896.173;37318 B16896.125;33637 B16896.168;41320 B16896.126;39236 B16\
    896.149;41640 B16896.127;45249 B16896.150;45854 B16896.128;34031 B16896.172;41927 B16896.187;3\
    6494 B16896.169;42624 B16896.130;45415 B16896.151;46396 B16896.185;45928 B16896.152;46727 B168\
    96.132;37622 B16896.177;42147 B16896.133;42193 B16896.162;46474 B16896.134;42496 B16896.153;43\
    140 B16896.135;46645 B16896.154;46910 B16896.136;42470 B16896.163;46604 B16896.188;43175 B1689\
    6.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-241823) 67108864, degreeTerms% "14741 1;14744 -\
    1;26331 -1;30035 -1;30093 -1;36295 -2;33448 -1;41361 -1;42515 -1;33622 -1;41293 -2;36483 -1;42\
    601 -2;45181 -1;45826 -2;45908 -1;46692 -2;37345 -1;41676 -1;41930 -1;46402 -1;42176 -1;46495 \
    -1;43161 -1;46919 -2;46606 -1;47405 -1;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14744 B16896.108;26331 B16896.109;30035 B16896.110;30093 B16896.111;36295 B16896.112;33448 B16\
    896.113;36295 B16896.114;41361 B16896.184;42515 B16896.116;33622 B16896.117;41293 B16896.118;3\
    6483 B16896.119;42601 B16896.120;45181 B16896.121;45826 B16896.122;45908 B16896.123;46692 B168\
    96.124;37345 B16896.125;41293 B16896.126;41676 B16896.127;45826 B16896.128;41930 B16896.129;42\
    601 B16896.130;46402 B16896.185;46692 B16896.132;42176 B16896.133;46495 B16896.134;43161 B1689\
    6.135;46919 B16896.136;46606 B16896.137;46919 B16896.138;47405 B16896.139;47483 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-241823) 67108864, degreeTerms% "14741 1;14744 -\
    1;26331 -1;30035 -1;33448 -1;36295 -2;30093 -1;41361 -1;42515 -1;37345 -1;41293 -2;41930 -1;42\
    601 -2;41676 -1;45826 -2;46402 -1;46692 -2;33622 -1;45181 -1;36483 -1;45908 -1;42176 -1;46495 \
    -1;46606 -1;46919 -2;43161 -1;47405 -1;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14744 B16896.108;26331 B16896.109;30035 B16896.110;30093 B16896.111;36295 B16896.112;33448 B16\
    896.113;36295 B16896.114;41361 B16896.184;42515 B16896.116;33622 B16896.117;41293 B16896.118;3\
    6483 B16896.119;42601 B16896.120;45181 B16896.121;45826 B16896.122;45908 B16896.123;46692 B168\
    96.124;37345 B16896.125;41293 B16896.126;41676 B16896.127;45826 B16896.128;41930 B16896.129;42\
    601 B16896.130;46402 B16896.185;46692 B16896.132;42176 B16896.133;46495 B16896.134;43161 B1689\
    6.135;46919 B16896.136;46606 B16896.137;46919 B16896.138;47405 B16896.139;47483 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (144661) 33554432, degreeTerms% "14741 1;1474\
    3 -1;27058 -1;30093 -1;33448 -1;36295 -1;38921 -1;41361 -2;42515 -1;34036 -1;36483 -1;4193\
    0 -1;42601 -1;45413 -2;45908 -2;46402 -2;46692 -2;39209 -1;41676 -1;45181 -1;45826 -1;4247\
    5 -1;43161 -1;46606 -1;46919 -1;47365 -1;47405 -2;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14743 B16896.108;27058 B16896.141;30093 B16896.111;33448 B16896.142;36295 B16896.112;38921 B16\
    896.143;41361 B16896.184;41361 B16896.190;42515 B16896.116;34036 B16896.145;36483 B16896.119;4\
    1930 B16896.146;42601 B16896.120;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B168\
    96.124;39209 B16896.149;41676 B16896.127;45181 B16896.150;45826 B16896.128;45413 B16896.151;46\
    402 B16896.185;45908 B16896.152;46692 B16896.132;42475 B16896.153;43161 B16896.135;46606 B1689\
    6.154;46919 B16896.136;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (144661) 33554432, degreeTerms% "14741 1;1474\
    3 -1;27058 -1;33448 -1;30093 -1;36295 -1;38921 -1;41361 -2;42515 -1;39209 -1;45181 -1;4167\
    6 -1;45826 -1;45413 -2;45908 -2;46402 -2;46692 -2;34036 -1;41930 -1;36483 -1;42601 -1;4247\
    5 -1;46606 -1;43161 -1;46919 -1;47365 -1;47405 -2;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14743 B16896.108;27058 B16896.141;30093 B16896.111;33448 B16896.142;36295 B16896.112;38921 B16\
    896.143;41361 B16896.184;41361 B16896.190;42515 B16896.116;34036 B16896.145;36483 B16896.119;4\
    1930 B16896.146;42601 B16896.120;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B168\
    96.124;39209 B16896.149;41676 B16896.127;45181 B16896.150;45826 B16896.128;45413 B16896.151;46\
    402 B16896.185;45908 B16896.152;46692 B16896.132;42475 B16896.153;43161 B16896.135;46606 B1689\
    6.154;46919 B16896.136;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (255207) 67108864, degreeTerms% "14741 1;1474\
    2 -1;30571 -1;33622 -1;37345 -1;41293 -1;34036 -1;36483 -1;41930 -1;42601 -1;39209 -1;4518\
    1 -1;41676 -1;45826 -1;45413 -1;45908 -1;46402 -1;46692 -1;37642 -1;42176 -2;46495 -1;4247\
    5 -2;43161 -2;46606 -2;46919 -2;47365 -1;47405 -2;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14742 B16896.108;30571 B16896.157;33622 B16896.117;37345 B16896.158;41293 B16896.118;34036 B16\
    896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;39209 B16896.159;45181 B16896.121;4\
    1676 B16896.160;45826 B16896.122;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B168\
    96.124;37642 B16896.161;42176 B16896.133;42176 B16896.162;46495 B16896.134;42475 B16896.153;43\
    161 B16896.135;46606 B16896.154;46919 B16896.136;42475 B16896.163;46606 B16896.137;43161 B1689\
    6.164;46919 B16896.138;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (255207) 67108864, degreeTerms% "14741 1;1474\
    2 -1;30571 -1;37345 -1;33622 -1;41293 -1;39209 -1;41676 -1;45181 -1;45826 -1;34036 -1;4193\
    0 -1;36483 -1;42601 -1;45413 -1;46402 -1;45908 -1;46692 -1;37642 -1;42176 -2;46495 -1;4247\
    5 -2;43161 -2;46606 -2;46919 -2;47365 -1;47405 -2;47483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14742 B16896.108;30571 B16896.157;33622 B16896.117;37345 B16896.158;41293 B16896.118;34036 B16\
    896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;39209 B16896.159;45181 B16896.121;4\
    1676 B16896.160;45826 B16896.122;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B168\
    96.124;37642 B16896.161;42176 B16896.133;42176 B16896.162;46495 B16896.134;42475 B16896.153;43\
    161 B16896.135;46606 B16896.154;46919 B16896.136;42475 B16896.163;46606 B16896.137;43161 B1689\
    6.164;46919 B16896.138;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1349315) 67108864, degreeTerms% "14745 1;1\
    4751 -1;26332 -1;30036 -1;30097 -1;36296 -1;33450 -1;36311 -1;41366 -1;42517 -1;33619 -1;4\
    1292 -1;36487 -1;42605 -1;45179 -1;45827 -1;45912 -1;46694 -1;37346 -1;41303 -1;41681 -1;4\
    5846 -1;41931 -1;42611 -1;46404 -1;46715 -1;42170 -1;46478 -1;43163 -1;46922 -1;46605 -1;4\
    6911 -1;47408 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14751 B16896.165;26332 B16896.109;30036 B16896.110;30097 B16896.111;36296 B16896.112;33450 B16\
    896.113;36311 B16896.114;41366 B16896.184;42517 B16896.116;33619 B16896.117;41292 B16896.118;3\
    6487 B16896.119;42605 B16896.120;45179 B16896.121;45827 B16896.122;45912 B16896.123;46694 B168\
    96.124;37346 B16896.125;41303 B16896.126;41681 B16896.127;45846 B16896.128;41931 B16896.129;42\
    611 B16896.130;46404 B16896.185;46715 B16896.132;42170 B16896.133;46478 B16896.180;43163 B1689\
    6.135;46922 B16896.136;46605 B16896.137;46911 B16896.138;47408 B16896.139;47484 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1459313) 67108864, degreeTerms% "14745 1;1\
    4750 -1;26348 -1;30036 -1;33469 -1;36296 -1;30102 -1;36311 -1;41377 -1;42517 -1;37324 -1;4\
    1292 -1;41957 -1;42605 -1;41643 -1;45827 -1;46414 -1;46694 -1;33613 -1;41303 -1;45214 -1;4\
    5846 -1;36475 -1;42611 -1;45918 -1;46715 -1;42155 -1;46478 -1;46640 -1;46922 -1;43142 -1;4\
    6911 -1;47413 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14750 B16896.165;26348 B16896.166;30036 B16896.110;33469 B16896.142;36296 B16896.112;30102 B16\
    896.167;36311 B16896.114;41377 B16896.190;42517 B16896.116;37324 B16896.158;41292 B16896.118;4\
    1957 B16896.181;42605 B16896.120;41643 B16896.160;45827 B16896.122;46414 B16896.191;46694 B168\
    96.124;33613 B16896.168;41303 B16896.126;45214 B16896.150;45846 B16896.128;36475 B16896.169;42\
    611 B16896.130;45918 B16896.152;46715 B16896.132;42155 B16896.162;46478 B16896.180;46640 B1689\
    6.182;46922 B16896.136;43142 B16896.164;46911 B16896.138;47413 B16896.156;47484 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2000551) 67108864, degreeTerms% "14745 1;1\
    4749 -1;27105 -1;30097 -1;33469 -1;36296 -1;38926 -1;41366 -1;41377 -1;42517 -1;34081 -1;3\
    6487 -1;41957 -1;42605 -1;45446 -1;45912 -1;46414 -1;46694 -1;39262 -1;41681 -1;45214 -1;4\
    5846 -1;45414 -1;46404 -1;45918 -1;46715 -1;42477 -1;43163 -1;46640 -1;46922 -1;47364 -1;4\
    7408 -1;47413 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14749 B16896.165;27105 B16896.141;30097 B16896.111;33469 B16896.142;36296 B16896.112;38926 B16\
    896.170;41366 B16896.184;41377 B16896.190;42517 B16896.116;34081 B16896.145;36487 B16896.119;4\
    1957 B16896.181;42605 B16896.120;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B168\
    96.124;39262 B16896.149;41681 B16896.127;45214 B16896.150;45846 B16896.128;45414 B16896.151;46\
    404 B16896.185;45918 B16896.152;46715 B16896.132;42477 B16896.174;43163 B16896.135;46640 B1689\
    6.182;46922 B16896.136;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-93087) 8388608, degreeTerms% "14745 1;1474\
    8 -1;27059 -1;33450 -1;30102 -1;36311 -1;38926 -1;41366 -1;41377 -1;42517 -1;39204 -1;4517\
    9 -1;41643 -1;45827 -1;45446 -1;45912 -1;46414 -1;46694 -1;34035 -1;41931 -1;36475 -1;4261\
    1 -1;45414 -1;46404 -1;45918 -1;46715 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;4740\
    8 -1;47413 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14748 B16896.165;27059 B16896.171;33450 B16896.113;30102 B16896.167;36311 B16896.114;38926 B16\
    896.170;41366 B16896.184;41377 B16896.190;42517 B16896.116;39204 B16896.159;45179 B16896.121;4\
    1643 B16896.160;45827 B16896.122;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B168\
    96.124;34035 B16896.172;41931 B16896.129;36475 B16896.169;42611 B16896.130;45414 B16896.151;46\
    404 B16896.185;45918 B16896.152;46715 B16896.132;42473 B16896.163;46605 B16896.137;43142 B1689\
    6.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-226353) 16777216, degreeTerms% "14745 1;14\
    747 -1;30535 -1;33619 -1;37324 -1;41292 -1;34081 -1;36487 -1;41957 -1;42605 -1;39204 -1;45\
    179 -1;41643 -1;45827 -1;45446 -1;45912 -1;46414 -1;46694 -1;37621 -1;42170 -1;42155 -1;46\
    478 -1;42477 -1;43163 -1;46640 -1;46922 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;47\
    408 -1;47413 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14747 B16896.165;30535 B16896.157;33619 B16896.117;37324 B16896.158;41292 B16896.118;34081 B16\
    896.145;36487 B16896.119;41957 B16896.181;42605 B16896.120;39204 B16896.159;45179 B16896.121;4\
    1643 B16896.160;45827 B16896.122;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B168\
    96.124;37621 B16896.161;42170 B16896.133;42155 B16896.162;46478 B16896.180;42477 B16896.174;43\
    163 B16896.135;46640 B16896.182;46922 B16896.136;42473 B16896.163;46605 B16896.137;43142 B1689\
    6.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1397597) 67108864, degreeTerms% "14745 1;1\
    4746 -1;30566 -1;37346 -1;33613 -1;41303 -1;39262 -1;41681 -1;45214 -1;45846 -1;34035 -1;4\
    1931 -1;36475 -1;42611 -1;45414 -1;46404 -1;45918 -1;46715 -1;37621 -1;42170 -1;42155 -1;4\
    6478 -1;42477 -1;43163 -1;46640 -1;46922 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;4\
    7408 -1;47413 -1;47484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14746 B16896.165;30566 B16896.173;37346 B16896.125;33613 B16896.168;41303 B16896.126;39262 B16\
    896.149;41681 B16896.127;45214 B16896.150;45846 B16896.128;34035 B16896.172;41931 B16896.129;3\
    6475 B16896.169;42611 B16896.130;45414 B16896.151;46404 B16896.185;45918 B16896.152;46715 B168\
    96.132;37621 B16896.161;42170 B16896.133;42155 B16896.162;46478 B16896.180;42477 B16896.174;43\
    163 B16896.135;46640 B16896.182;46922 B16896.136;42473 B16896.163;46605 B16896.137;43142 B1689\
    6.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-48349) 4194304, degreeTerms% "14752 1;1475\
    8 -1;26333 -1;30037 -1;30098 -1;36297 -1;33449 -1;36303 -1;41367 -1;42518 -1;33625 -1;4129\
    4 -1;36490 -1;42607 -1;45182 -1;45828 -1;45913 -1;46695 -1;37342 -1;41282 -1;41679 -1;4583\
    6 -1;41929 -1;42578 -1;46403 -1;46704 -1;42174 -1;46459 -1;43165 -1;46925 -1;46603 -1;4688\
    8 -1;47409 -1;47485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14758 B16896.165;26333 B16896.109;30037 B16896.110;30098 B16896.111;36297 B16896.112;33449 B16\
    896.113;36303 B16896.114;41367 B16896.184;42518 B16896.116;33625 B16896.117;41294 B16896.118;3\
    6490 B16896.119;42607 B16896.120;45182 B16896.121;45828 B16896.122;45913 B16896.123;46695 B168\
    96.124;37342 B16896.125;41282 B16896.126;41679 B16896.127;45836 B16896.128;41929 B16896.129;42\
    578 B16896.130;46403 B16896.185;46704 B16896.132;42174 B16896.133;46459 B16896.180;43165 B1689\
    6.135;46925 B16896.136;46603 B16896.137;46888 B16896.138;47409 B16896.139;47485 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-58371) 33554432, degreeTerms% "14752 1;1475\
    7 -1;26340 -1;30037 -1;33478 -1;36297 -1;30083 -1;36303 -1;41370 -1;42518 -1;37354 -1;4129\
    4 -1;41964 -1;42607 -1;41655 -1;45828 -1;46421 -1;46695 -1;33592 -1;41282 -1;45193 -1;4583\
    6 -1;36458 -1;42578 -1;45898 -1;46704 -1;42143 -1;46459 -1;46654 -1;46925 -1;43133 -1;4688\
    8 -1;47395 -1;47485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14757 B16896.165;26340 B16896.166;30037 B16896.110;33478 B16896.142;36297 B16896.112;30083 B16\
    896.167;36303 B16896.114;41370 B16896.144;42518 B16896.116;37354 B16896.158;41294 B16896.118;4\
    1964 B16896.181;42607 B16896.120;41655 B16896.160;45828 B16896.122;46421 B16896.148;46695 B168\
    96.124;33592 B16896.168;41282 B16896.126;45193 B16896.150;45836 B16896.128;36458 B16896.169;42\
    578 B16896.130;45898 B16896.152;46704 B16896.132;42143 B16896.162;46459 B16896.180;46654 B1689\
    6.154;46925 B16896.136;43133 B16896.164;46888 B16896.138;47395 B16896.156;47485 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-741739) 33554432, degreeTerms% "14752 1;14756 -\
    1;27106 -1;30098 -1;33478 -1;36297 -1;38925 -1;41367 -1;41370 -1;42518 -1;34102 -1;36490 -1;41\
    964 -1;42607 -1;45447 -1;45913 -1;46421 -1;46695 -1;39243 -1;41679 -1;45193 -1;45836 -1;45412 \
    -1;46403 -1;45898 -1;46704 -1;42500 -1;43165 -1;46654 -1;46925 -1;47359 -1;47409 -1;47395 -1;4\
    7485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14756 B16896.165;27106 B16896.141;30098 B16896.111;33478 B16896.142;36297 B16896.112;38925 B16\
    896.170;41367 B16896.184;41370 B16896.144;42518 B16896.116;34102 B16896.145;36490 B16896.119;4\
    1964 B16896.181;42607 B16896.120;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B168\
    96.124;39243 B16896.149;41679 B16896.127;45193 B16896.150;45836 B16896.128;45412 B16896.151;46\
    403 B16896.185;45898 B16896.152;46704 B16896.132;42500 B16896.174;43165 B16896.135;46654 B1689\
    6.154;46925 B16896.136;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-197105) 67108864, degreeTerms% "14752 1;14755 -\
    1;27057 -1;33449 -1;30083 -1;36303 -1;38925 -1;41367 -1;41370 -1;42518 -1;39207 -1;45182 -1;41\
    655 -1;45828 -1;45447 -1;45913 -1;46421 -1;46695 -1;34030 -1;41929 -1;36458 -1;42578 -1;45412 \
    -1;46403 -1;45898 -1;46704 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;4\
    7485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14755 B16896.165;27057 B16896.171;33449 B16896.113;30083 B16896.167;36303 B16896.114;38925 B16\
    896.170;41367 B16896.184;41370 B16896.144;42518 B16896.116;39207 B16896.159;45182 B16896.121;4\
    1655 B16896.160;45828 B16896.122;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B168\
    96.124;34030 B16896.172;41929 B16896.129;36458 B16896.169;42578 B16896.130;45412 B16896.151;46\
    403 B16896.185;45898 B16896.152;46704 B16896.132;42459 B16896.176;46603 B16896.137;43133 B1689\
    6.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-146553) 33554432, degreeTerms% "14752 1;14754 -\
    1;30574 -1;33625 -1;37354 -1;41294 -1;34102 -1;36490 -1;41964 -1;42607 -1;39207 -1;45182 -1;41\
    655 -1;45828 -1;45447 -1;45913 -1;46421 -1;46695 -1;37612 -1;42174 -1;42143 -1;46459 -1;42500 \
    -1;43165 -1;46654 -1;46925 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;4\
    7485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14754 B16896.165;30574 B16896.157;33625 B16896.117;37354 B16896.158;41294 B16896.118;34102 B16\
    896.145;36490 B16896.119;41964 B16896.181;42607 B16896.120;39207 B16896.159;45182 B16896.121;4\
    1655 B16896.160;45828 B16896.122;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B168\
    96.124;37612 B16896.177;42174 B16896.133;42143 B16896.162;46459 B16896.180;42500 B16896.174;43\
    165 B16896.135;46654 B16896.154;46925 B16896.136;42459 B16896.176;46603 B16896.137;43133 B1689\
    6.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-649953) 67108864, degreeTerms% "14752 1;14753 -\
    1;30526 -1;37342 -1;33592 -1;41282 -1;39243 -1;41679 -1;45193 -1;45836 -1;34030 -1;41929 -1;36\
    458 -1;42578 -1;45412 -1;46403 -1;45898 -1;46704 -1;37612 -1;42174 -1;42143 -1;46459 -1;42500 \
    -1;43165 -1;46654 -1;46925 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;4\
    7485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14753 B16896.165;30526 B16896.173;37342 B16896.125;33592 B16896.168;41282 B16896.126;39243 B16\
    896.149;41679 B16896.127;45193 B16896.150;45836 B16896.128;34030 B16896.172;41929 B16896.129;3\
    6458 B16896.169;42578 B16896.130;45412 B16896.151;46403 B16896.185;45898 B16896.152;46704 B168\
    96.132;37612 B16896.177;42174 B16896.133;42143 B16896.162;46459 B16896.180;42500 B16896.174;43\
    165 B16896.135;46654 B16896.154;46925 B16896.136;42459 B16896.176;46603 B16896.137;43133 B1689\
    6.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (104855) 67108864, degreeTerms% "14759 1;1476\
    5 -1;26334 -1;30039 -1;30094 -1;36298 -1;33445 -1;36322 -1;41360 -1;42519 -1;33624 -1;4129\
    8 -1;36485 -1;42603 -1;45177 -1;45829 -1;45909 -1;46697 -1;37347 -1;41332 -1;41677 -1;4585\
    6 -1;41925 -1;42622 -1;46399 -1;46730 -1;42177 -1;46497 -1;43162 -1;46921 -1;46602 -1;4692\
    9 -1;47406 -1;47486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14765 B16896.165;26334 B16896.109;30039 B16896.110;30094 B16896.111;36298 B16896.112;33445 B16\
    896.113;36322 B16896.114;41360 B16896.184;42519 B16896.116;33624 B16896.117;41298 B16896.118;3\
    6485 B16896.119;42603 B16896.120;45177 B16896.121;45829 B16896.122;45909 B16896.123;46697 B168\
    96.124;37347 B16896.125;41332 B16896.126;41677 B16896.127;45856 B16896.128;41925 B16896.129;42\
    622 B16896.130;46399 B16896.185;46730 B16896.132;42177 B16896.133;46497 B16896.134;43162 B1689\
    6.135;46921 B16896.136;46602 B16896.137;46929 B16896.138;47406 B16896.139;47486 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-345087) 67108864, degreeTerms% "14759 1;14764 -\
    1;26364 -1;30039 -1;33493 -1;36298 -1;30118 -1;36322 -1;41385 -1;42519 -1;37386 -1;41298 -1;41\
    937 -1;42603 -1;41701 -1;45829 -1;46429 -1;46697 -1;33654 -1;41332 -1;45238 -1;45856 -1;36493 \
    -1;42622 -1;45926 -1;46730 -1;42221 -1;46497 -1;46626 -1;46921 -1;43174 -1;46929 -1;47420 -1;4\
    7486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14764 B16896.165;26364 B16896.166;30039 B16896.110;33493 B16896.142;36298 B16896.112;30118 B16\
    896.167;36322 B16896.114;41385 B16896.144;42519 B16896.116;37386 B16896.158;41298 B16896.118;4\
    1937 B16896.146;42603 B16896.120;41701 B16896.160;45829 B16896.122;46429 B16896.148;46697 B168\
    96.124;33654 B16896.168;41332 B16896.126;45238 B16896.150;45856 B16896.128;36493 B16896.169;42\
    622 B16896.130;45926 B16896.152;46730 B16896.132;42221 B16896.162;46497 B16896.134;46626 B1689\
    6.154;46921 B16896.136;43174 B16896.164;46929 B16896.138;47420 B16896.156;47486 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-29499) 16777216, degreeTerms% "14759 1;1476\
    3 -1;27068 -1;30094 -1;33493 -1;36298 -1;38912 -1;41360 -1;41385 -1;42519 -1;34057 -1;3648\
    5 -1;41937 -1;42603 -1;45415 -1;45909 -1;46429 -1;46697 -1;39219 -1;41677 -1;45238 -1;4585\
    6 -1;45408 -1;46399 -1;45926 -1;46730 -1;42491 -1;43162 -1;46626 -1;46921 -1;47363 -1;4740\
    6 -1;47420 -1;47486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14763 B16896.165;27068 B16896.141;30094 B16896.111;33493 B16896.142;36298 B16896.112;38912 B16\
    896.170;41360 B16896.184;41385 B16896.144;42519 B16896.116;34057 B16896.145;36485 B16896.119;4\
    1937 B16896.146;42603 B16896.120;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B168\
    96.124;39219 B16896.149;41677 B16896.127;45238 B16896.150;45856 B16896.128;45408 B16896.151;46\
    399 B16896.185;45926 B16896.152;46730 B16896.132;42491 B16896.153;43162 B16896.135;46626 B1689\
    6.154;46921 B16896.136;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-629559) 67108864, degreeTerms% "14759 1;14762 -\
    1;27053 -1;33445 -1;30118 -1;36322 -1;38912 -1;41360 -1;41385 -1;42519 -1;39202 -1;45177 -1;41\
    701 -1;45829 -1;45415 -1;45909 -1;46429 -1;46697 -1;34028 -1;41925 -1;36493 -1;42622 -1;45408 \
    -1;46399 -1;45926 -1;46730 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47406 -1;47420 -1;4\
    7486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14762 B16896.165;27053 B16896.171;33445 B16896.113;30118 B16896.167;36322 B16896.114;38912 B16\
    896.170;41360 B16896.184;41385 B16896.144;42519 B16896.116;39202 B16896.159;45177 B16896.121;4\
    1701 B16896.160;45829 B16896.122;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B168\
    96.124;34028 B16896.172;41925 B16896.129;36493 B16896.169;42622 B16896.130;45408 B16896.151;46\
    399 B16896.185;45926 B16896.152;46730 B16896.132;42469 B16896.163;46602 B16896.137;43174 B1689\
    6.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-682661) 67108864, degreeTerms% "14759 1;14\
    761 -1;30573 -1;33624 -1;37386 -1;41298 -1;34057 -1;36485 -1;41937 -1;42603 -1;39202 -1;45\
    177 -1;41701 -1;45829 -1;45415 -1;45909 -1;46429 -1;46697 -1;37643 -1;42177 -1;42221 -1;46\
    497 -1;42491 -1;43162 -1;46626 -1;46921 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47\
    406 -1;47420 -1;47486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14761 B16896.165;30573 B16896.157;33624 B16896.117;37386 B16896.158;41298 B16896.118;34057 B16\
    896.145;36485 B16896.119;41937 B16896.146;42603 B16896.120;39202 B16896.159;45177 B16896.121;4\
    1701 B16896.160;45829 B16896.122;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B168\
    96.124;37643 B16896.161;42177 B16896.133;42221 B16896.162;46497 B16896.134;42491 B16896.153;43\
    162 B16896.135;46626 B16896.154;46921 B16896.136;42469 B16896.163;46602 B16896.137;43174 B1689\
    6.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-728475) 67108864, degreeTerms% "14759 1;14\
    760 -1;30577 -1;37347 -1;33654 -1;41332 -1;39219 -1;41677 -1;45238 -1;45856 -1;34028 -1;41\
    925 -1;36493 -1;42622 -1;45408 -1;46399 -1;45926 -1;46730 -1;37643 -1;42177 -1;42221 -1;46\
    497 -1;42491 -1;43162 -1;46626 -1;46921 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47\
    406 -1;47420 -1;47486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14760 B16896.165;30577 B16896.173;37347 B16896.125;33654 B16896.168;41332 B16896.126;39219 B16\
    896.149;41677 B16896.127;45238 B16896.150;45856 B16896.128;34028 B16896.172;41925 B16896.129;3\
    6493 B16896.169;42622 B16896.130;45408 B16896.151;46399 B16896.185;45926 B16896.152;46730 B168\
    96.132;37643 B16896.161;42177 B16896.133;42221 B16896.162;46497 B16896.134;42491 B16896.153;43\
    162 B16896.135;46626 B16896.154;46921 B16896.136;42469 B16896.163;46602 B16896.137;43174 B1689\
    6.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-150197) 67108864, degreeTerms% "14766 1;14\
    772 -1;26335 -1;30040 -1;30095 -1;36299 -1;33451 -1;36324 -1;41362 -1;42521 -1;33623 -1;41\
    299 -1;36484 -1;42604 -1;45183 -1;45830 -1;45911 -1;46698 -1;37343 -1;41330 -1;41675 -1;45\
    858 -1;41930 -1;42628 -1;46405 -1;46734 -1;42173 -1;46496 -1;43160 -1;46920 -1;46606 -1;46\
    932 -1;47407 -1;47487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14772 B16896.165;26335 B16896.109;30040 B16896.110;30095 B16896.111;36299 B16896.112;33451 B16\
    896.113;36324 B16896.114;41362 B16896.184;42521 B16896.116;33623 B16896.117;41299 B16896.118;3\
    6484 B16896.119;42604 B16896.120;45183 B16896.121;45830 B16896.122;45911 B16896.123;46698 B168\
    96.124;37343 B16896.125;41330 B16896.126;41675 B16896.127;45858 B16896.128;41930 B16896.187;42\
    628 B16896.130;46405 B16896.185;46734 B16896.132;42173 B16896.133;46496 B16896.134;43160 B1689\
    6.135;46920 B16896.136;46606 B16896.188;46932 B16896.138;47407 B16896.139;47487 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1017209) 67108864, degreeTerms% "14766 1;1\
    4771 -1;26366 -1;30040 -1;33499 -1;36299 -1;30123 -1;36324 -1;41390 -1;42521 -1;37387 -1;4\
    1299 -1;41948 -1;42604 -1;41706 -1;45830 -1;46431 -1;46698 -1;33643 -1;41330 -1;45231 -1;4\
    5858 -1;36495 -1;42628 -1;45930 -1;46734 -1;42200 -1;46496 -1;46618 -1;46920 -1;43177 -1;4\
    6932 -1;47422 -1;47487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14771 B16896.165;26366 B16896.166;30040 B16896.110;33499 B16896.142;36299 B16896.112;30123 B16\
    896.167;36324 B16896.114;41390 B16896.144;42521 B16896.116;37387 B16896.158;41299 B16896.118;4\
    1948 B16896.181;42604 B16896.120;41706 B16896.160;45830 B16896.122;46431 B16896.148;46698 B168\
    96.124;33643 B16896.168;41330 B16896.126;45231 B16896.150;45858 B16896.128;36495 B16896.169;42\
    628 B16896.130;45930 B16896.152;46734 B16896.132;42200 B16896.162;46496 B16896.134;46618 B1689\
    6.182;46920 B16896.136;43177 B16896.164;46932 B16896.138;47422 B16896.156;47487 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-808633) 67108864, degreeTerms% "14766 1;14\
    770 -1;27077 -1;30095 -1;33499 -1;36299 -1;38922 -1;41362 -1;41390 -1;42521 -1;34047 -1;36\
    484 -1;41948 -1;42604 -1;45426 -1;45911 -1;46431 -1;46698 -1;39198 -1;41675 -1;45231 -1;45\
    858 -1;45417 -1;46405 -1;45930 -1;46734 -1;42464 -1;43160 -1;46618 -1;46920 -1;47360 -1;47\
    407 -1;47422 -1;47487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14770 B16896.165;27077 B16896.141;30095 B16896.111;33499 B16896.142;36299 B16896.112;38922 B16\
    896.170;41362 B16896.184;41390 B16896.144;42521 B16896.116;34047 B16896.145;36484 B16896.119;4\
    1948 B16896.181;42604 B16896.120;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B168\
    96.124;39198 B16896.149;41675 B16896.127;45231 B16896.150;45858 B16896.128;45417 B16896.151;46\
    405 B16896.185;45930 B16896.152;46734 B16896.132;42464 B16896.153;43160 B16896.135;46618 B1689\
    6.182;46920 B16896.136;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-329589) 33554432, degreeTerms% "14766 1;14\
    769 -1;27062 -1;33451 -1;30123 -1;36324 -1;38922 -1;41362 -1;41390 -1;42521 -1;39211 -1;45\
    183 -1;41706 -1;45830 -1;45426 -1;45911 -1;46431 -1;46698 -1;34032 -1;41930 -1;36495 -1;42\
    628 -1;45417 -1;46405 -1;45930 -1;46734 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47\
    407 -1;47422 -1;47487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14769 B16896.165;27062 B16896.171;33451 B16896.113;30123 B16896.167;36324 B16896.114;38922 B16\
    896.170;41362 B16896.184;41390 B16896.144;42521 B16896.116;39211 B16896.159;45183 B16896.121;4\
    1706 B16896.160;45830 B16896.122;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B168\
    96.124;34032 B16896.172;41930 B16896.187;36495 B16896.169;42628 B16896.130;45417 B16896.151;46\
    405 B16896.185;45930 B16896.152;46734 B16896.132;42472 B16896.163;46606 B16896.188;43177 B1689\
    6.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17008
end
end

/- ENReplay.Batches.Degree.B0266 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-846497) 67108864, degreeTerms% "14766 1;14768 -\
    1;30572 -1;33623 -1;37387 -1;41299 -1;34047 -1;36484 -1;41948 -1;42604 -1;39211 -1;45183 -1;41\
    706 -1;45830 -1;45426 -1;45911 -1;46431 -1;46698 -1;37630 -1;42173 -1;42200 -1;46496 -1;42464 \
    -1;43160 -1;46618 -1;46920 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47407 -1;47422 -1;4\
    7487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14768 B16896.165;30572 B16896.157;33623 B16896.117;37387 B16896.158;41299 B16896.118;34047 B16\
    896.145;36484 B16896.119;41948 B16896.181;42604 B16896.120;39211 B16896.159;45183 B16896.121;4\
    1706 B16896.160;45830 B16896.122;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B168\
    96.124;37630 B16896.177;42173 B16896.133;42200 B16896.162;46496 B16896.134;42464 B16896.153;43\
    160 B16896.135;46618 B16896.182;46920 B16896.136;42472 B16896.163;46606 B16896.188;43177 B1689\
    6.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-511701) 67108864, degreeTerms% "14766 1;14767 -\
    1;30545 -1;37343 -1;33643 -1;41330 -1;39198 -1;41675 -1;45231 -1;45858 -1;34032 -1;41930 -1;36\
    495 -1;42628 -1;45417 -1;46405 -1;45930 -1;46734 -1;37630 -1;42173 -1;42200 -1;46496 -1;42464 \
    -1;43160 -1;46618 -1;46920 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47407 -1;47422 -1;4\
    7487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14767 B16896.165;30545 B16896.173;37343 B16896.125;33643 B16896.168;41330 B16896.126;39198 B16\
    896.149;41675 B16896.127;45231 B16896.150;45858 B16896.128;34032 B16896.172;41930 B16896.187;3\
    6495 B16896.169;42628 B16896.130;45417 B16896.151;46405 B16896.185;45930 B16896.152;46734 B168\
    96.132;37630 B16896.177;42173 B16896.133;42200 B16896.162;46496 B16896.134;42464 B16896.153;43\
    160 B16896.135;46618 B16896.182;46920 B16896.136;42472 B16896.163;46606 B16896.188;43177 B1689\
    6.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-614225) 33554432, degreeTerms% "14773 1;14779 -\
    1;26336 -1;30041 -1;30099 -1;36300 -1;33446 -1;36323 -1;41364 -1;42523 -1;33620 -1;41296 -1;36\
    488 -1;42609 -1;45176 -1;45831 -1;45914 -1;46701 -1;37348 -1;41333 -1;41682 -1;45857 -1;41926 \
    -1;42623 -1;46401 -1;46731 -1;42171 -1;46494 -1;43164 -1;46923 -1;46601 -1;46928 -1;47410 -1;4\
    7488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14779 B16896.165;26336 B16896.109;30041 B16896.110;30099 B16896.111;36300 B16896.112;33446 B16\
    896.113;36323 B16896.114;41364 B16896.184;42523 B16896.116;33620 B16896.117;41296 B16896.118;3\
    6488 B16896.119;42609 B16896.120;45176 B16896.121;45831 B16896.122;45914 B16896.123;46701 B168\
    96.124;37348 B16896.125;41333 B16896.126;41682 B16896.127;45857 B16896.128;41926 B16896.187;42\
    623 B16896.130;46401 B16896.185;46731 B16896.132;42171 B16896.133;46494 B16896.134;43164 B1689\
    6.135;46923 B16896.136;46601 B16896.188;46928 B16896.138;47410 B16896.139;47488 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-303877) 16777216, degreeTerms% "14773 1;14778 -\
    1;26365 -1;30041 -1;33511 -1;36300 -1;30119 -1;36323 -1;41387 -1;42523 -1;37375 -1;41296 -1;41\
    971 -1;42609 -1;41693 -1;45831 -1;46433 -1;46701 -1;33653 -1;41333 -1;45258 -1;45857 -1;36492 \
    -1;42623 -1;45927 -1;46731 -1;42211 -1;46494 -1;46652 -1;46923 -1;43167 -1;46928 -1;47421 -1;4\
    7488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14778 B16896.165;26365 B16896.166;30041 B16896.110;33511 B16896.142;36300 B16896.112;30119 B16\
    896.167;36323 B16896.114;41387 B16896.144;42523 B16896.116;37375 B16896.158;41296 B16896.118;4\
    1971 B16896.146;42609 B16896.120;41693 B16896.160;45831 B16896.122;46433 B16896.148;46701 B168\
    96.124;33653 B16896.168;41333 B16896.126;45258 B16896.150;45857 B16896.128;36492 B16896.169;42\
    623 B16896.130;45927 B16896.152;46731 B16896.132;42211 B16896.162;46494 B16896.134;46652 B1689\
    6.154;46923 B16896.136;43167 B16896.164;46928 B16896.138;47421 B16896.156;47488 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-476689) 33554432, degreeTerms% "14773 1;14777 -\
    1;27107 -1;30099 -1;33511 -1;36300 -1;38919 -1;41364 -1;41387 -1;42523 -1;34087 -1;36488 -1;41\
    971 -1;42609 -1;45435 -1;45914 -1;46433 -1;46701 -1;39263 -1;41682 -1;45258 -1;45857 -1;45410 \
    -1;46401 -1;45927 -1;46731 -1;42486 -1;43164 -1;46652 -1;46923 -1;47357 -1;47410 -1;47421 -1;4\
    7488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14777 B16896.165;27107 B16896.141;30099 B16896.111;33511 B16896.142;36300 B16896.112;38919 B16\
    896.170;41364 B16896.184;41387 B16896.144;42523 B16896.116;34087 B16896.145;36488 B16896.119;4\
    1971 B16896.146;42609 B16896.120;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B168\
    96.124;39263 B16896.149;41682 B16896.127;45258 B16896.150;45857 B16896.128;45410 B16896.151;46\
    401 B16896.185;45927 B16896.152;46731 B16896.132;42486 B16896.174;43164 B16896.135;46652 B1689\
    6.154;46923 B16896.136;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-636033) 67108864, degreeTerms% "14773 1;14776 -\
    1;27054 -1;33446 -1;30119 -1;36323 -1;38919 -1;41364 -1;41387 -1;42523 -1;39190 -1;45176 -1;41\
    693 -1;45831 -1;45435 -1;45914 -1;46433 -1;46701 -1;34027 -1;41926 -1;36492 -1;42623 -1;45410 \
    -1;46401 -1;45927 -1;46731 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;47410 -1;47421 -1;4\
    7488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14776 B16896.165;27054 B16896.171;33446 B16896.113;30119 B16896.167;36323 B16896.114;38919 B16\
    896.170;41364 B16896.184;41387 B16896.144;42523 B16896.116;39190 B16896.159;45176 B16896.121;4\
    1693 B16896.160;45831 B16896.122;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B168\
    96.124;34027 B16896.172;41926 B16896.187;36492 B16896.169;42623 B16896.130;45410 B16896.151;46\
    401 B16896.185;45927 B16896.152;46731 B16896.132;42455 B16896.163;46601 B16896.188;43167 B1689\
    6.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-73689) 4194304, degreeTerms% "14773 1;1477\
    5 -1;30544 -1;33620 -1;37375 -1;41296 -1;34087 -1;36488 -1;41971 -1;42609 -1;39190 -1;4517\
    6 -1;41693 -1;45831 -1;45435 -1;45914 -1;46433 -1;46701 -1;37629 -1;42171 -1;42211 -1;4649\
    4 -1;42486 -1;43164 -1;46652 -1;46923 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;4741\
    0 -1;47421 -1;47488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14775 B16896.165;30544 B16896.157;33620 B16896.117;37375 B16896.158;41296 B16896.118;34087 B16\
    896.145;36488 B16896.119;41971 B16896.146;42609 B16896.120;39190 B16896.159;45176 B16896.121;4\
    1693 B16896.160;45831 B16896.122;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B168\
    96.124;37629 B16896.161;42171 B16896.133;42211 B16896.162;46494 B16896.134;42486 B16896.174;43\
    164 B16896.135;46652 B16896.154;46923 B16896.136;42455 B16896.163;46601 B16896.188;43167 B1689\
    6.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-242549) 16777216, degreeTerms% "14773 1;14774 -\
    1;30576 -1;37348 -1;33653 -1;41333 -1;39263 -1;41682 -1;45258 -1;45857 -1;34027 -1;41926 -1;36\
    492 -1;42623 -1;45410 -1;46401 -1;45927 -1;46731 -1;37629 -1;42171 -1;42211 -1;46494 -1;42486 \
    -1;43164 -1;46652 -1;46923 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;47410 -1;47421 -1;4\
    7488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14774 B16896.165;30576 B16896.173;37348 B16896.125;33653 B16896.168;41333 B16896.126;39263 B16\
    896.149;41682 B16896.127;45258 B16896.150;45857 B16896.128;34027 B16896.172;41926 B16896.187;3\
    6492 B16896.169;42623 B16896.130;45410 B16896.151;46401 B16896.185;45927 B16896.152;46731 B168\
    96.132;37629 B16896.161;42171 B16896.133;42211 B16896.162;46494 B16896.134;42486 B16896.174;43\
    164 B16896.135;46652 B16896.154;46923 B16896.136;42455 B16896.163;46601 B16896.188;43167 B1689\
    6.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-896475) 33554432, degreeTerms% "14780 1;14786 -\
    1;26337 -1;30042 -1;30079 -1;36301 -1;33473 -1;36330 -1;41368 -1;42535 -1;33584 -1;41277 -1;36\
    454 -1;42574 -1;45184 -1;45833 -1;45895 -1;46702 -1;37349 -1;41334 -1;41650 -1;45868 -1;41959 \
    -1;42659 -1;46420 -1;46752 -1;42132 -1;46451 -1;43128 -1;46884 -1;46656 -1;46958 -1;47389 -1;4\
    7489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14786 B16896.165;26337 B16896.109;30042 B16896.110;30079 B16896.111;36301 B16896.112;33473 B16\
    896.113;36330 B16896.114;41368 B16896.115;42535 B16896.116;33584 B16896.117;41277 B16896.118;3\
    6454 B16896.119;42574 B16896.120;45184 B16896.121;45833 B16896.122;45895 B16896.123;46702 B168\
    96.124;37349 B16896.125;41334 B16896.126;41650 B16896.127;45868 B16896.128;41959 B16896.187;42\
    659 B16896.130;46420 B16896.131;46752 B16896.132;42132 B16896.133;46451 B16896.134;43128 B1689\
    6.135;46884 B16896.136;46656 B16896.188;46958 B16896.138;47389 B16896.139;47489 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-504311) 33554432, degreeTerms% "14780 1;14785 -\
    1;26372 -1;30042 -1;33512 -1;36301 -1;30142 -1;36330 -1;41402 -1;42535 -1;37366 -1;41277 -1;41\
    966 -1;42574 -1;41718 -1;45833 -1;46435 -1;46702 -1;33661 -1;41334 -1;45259 -1;45868 -1;36514 \
    -1;42659 -1;45949 -1;46752 -1;42213 -1;46451 -1;46629 -1;46884 -1;43191 -1;46958 -1;47428 -1;4\
    7489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14785 B16896.165;26372 B16896.166;30042 B16896.110;33512 B16896.142;36301 B16896.112;30142 B16\
    896.167;36330 B16896.114;41402 B16896.144;42535 B16896.116;37366 B16896.158;41277 B16896.118;4\
    1966 B16896.146;42574 B16896.120;41718 B16896.160;45833 B16896.122;46435 B16896.148;46702 B168\
    96.124;33661 B16896.168;41334 B16896.126;45259 B16896.150;45868 B16896.128;36514 B16896.169;42\
    659 B16896.130;45949 B16896.152;46752 B16896.132;42213 B16896.162;46451 B16896.134;46629 B1689\
    6.154;46884 B16896.136;43191 B16896.164;46958 B16896.138;47428 B16896.189;47489 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1564693) 67108864, degreeTerms% "14780 1;1\
    4784 -1;27097 -1;30079 -1;33512 -1;36301 -1;38948 -1;41368 -1;41402 -1;42535 -1;34068 -1;3\
    6454 -1;41966 -1;42574 -1;45440 -1;45895 -1;46435 -1;46702 -1;39252 -1;41650 -1;45259 -1;4\
    5868 -1;45454 -1;46420 -1;45949 -1;46752 -1;42454 -1;43128 -1;46629 -1;46884 -1;47354 -1;4\
    7389 -1;47428 -1;47489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14784 B16896.165;27097 B16896.141;30079 B16896.111;33512 B16896.142;36301 B16896.112;38948 B16\
    896.143;41368 B16896.115;41402 B16896.144;42535 B16896.116;34068 B16896.145;36454 B16896.119;4\
    1966 B16896.146;42574 B16896.120;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B168\
    96.124;39252 B16896.149;41650 B16896.127;45259 B16896.150;45868 B16896.128;45454 B16896.151;46\
    420 B16896.131;45949 B16896.152;46752 B16896.132;42454 B16896.174;43128 B16896.135;46629 B1689\
    6.154;46884 B16896.136;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1156793) 67108864, degreeTerms% "14780 1;1\
    4783 -1;27115 -1;33473 -1;30142 -1;36330 -1;38948 -1;41368 -1;41402 -1;42535 -1;39239 -1;4\
    5184 -1;41718 -1;45833 -1;45440 -1;45895 -1;46435 -1;46702 -1;34103 -1;41959 -1;36514 -1;4\
    2659 -1;45454 -1;46420 -1;45949 -1;46752 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;4\
    7389 -1;47428 -1;47489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14783 B16896.165;27115 B16896.171;33473 B16896.113;30142 B16896.167;36330 B16896.114;38948 B16\
    896.143;41368 B16896.115;41402 B16896.144;42535 B16896.116;39239 B16896.159;45184 B16896.121;4\
    1718 B16896.160;45833 B16896.122;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B168\
    96.124;34103 B16896.172;41959 B16896.187;36514 B16896.169;42659 B16896.130;45454 B16896.151;46\
    420 B16896.131;45949 B16896.152;46752 B16896.132;42497 B16896.176;46656 B16896.188;43191 B1689\
    6.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-825023) 67108864, degreeTerms% "14780 1;14\
    782 -1;30519 -1;33584 -1;37366 -1;41277 -1;34068 -1;36454 -1;41966 -1;42574 -1;39239 -1;45\
    184 -1;41718 -1;45833 -1;45440 -1;45895 -1;46435 -1;46702 -1;37602 -1;42132 -1;42213 -1;46\
    451 -1;42454 -1;43128 -1;46629 -1;46884 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;47\
    389 -1;47428 -1;47489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14782 B16896.165;30519 B16896.157;33584 B16896.117;37366 B16896.158;41277 B16896.118;34068 B16\
    896.145;36454 B16896.119;41966 B16896.146;42574 B16896.120;39239 B16896.159;45184 B16896.121;4\
    1718 B16896.160;45833 B16896.122;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B168\
    96.124;37602 B16896.161;42132 B16896.133;42213 B16896.162;46451 B16896.134;42454 B16896.174;43\
    128 B16896.135;46629 B16896.154;46884 B16896.136;42497 B16896.176;46656 B16896.188;43191 B1689\
    6.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1281875) 67108864, degreeTerms% "14780 1;1\
    4781 -1;30584 -1;37349 -1;33661 -1;41334 -1;39252 -1;41650 -1;45259 -1;45868 -1;34103 -1;4\
    1959 -1;36514 -1;42659 -1;45454 -1;46420 -1;45949 -1;46752 -1;37602 -1;42132 -1;42213 -1;4\
    6451 -1;42454 -1;43128 -1;46629 -1;46884 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;4\
    7389 -1;47428 -1;47489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14781 B16896.165;30584 B16896.173;37349 B16896.125;33661 B16896.168;41334 B16896.126;39252 B16\
    896.149;41650 B16896.127;45259 B16896.150;45868 B16896.128;34103 B16896.172;41959 B16896.187;3\
    6514 B16896.169;42659 B16896.130;45454 B16896.151;46420 B16896.131;45949 B16896.152;46752 B168\
    96.132;37602 B16896.161;42132 B16896.133;42213 B16896.162;46451 B16896.134;42454 B16896.174;43\
    128 B16896.135;46629 B16896.154;46884 B16896.136;42497 B16896.176;46656 B16896.188;43191 B1689\
    6.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1321) 16777216, degreeTerms% "14787 1;1479\
    3 -1;26338 -1;30043 -1;30081 -1;36302 -1;33464 -1;36326 -1;41369 -1;42536 -1;33586 -1;4127\
    9 -1;36456 -1;42577 -1;45186 -1;45835 -1;45897 -1;46703 -1;37319 -1;41321 -1;41638 -1;4586\
    2 -1;41952 -1;42652 -1;46410 -1;46745 -1;42133 -1;46453 -1;43129 -1;46886 -1;46641 -1;4695\
    1 -1;47391 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14793 B16896.165;26338 B16896.109;30043 B16896.110;30081 B16896.111;36302 B16896.112;33464 B16\
    896.113;36326 B16896.114;41369 B16896.184;42536 B16896.116;33586 B16896.117;41279 B16896.118;3\
    6456 B16896.119;42577 B16896.120;45186 B16896.121;45835 B16896.122;45897 B16896.123;46703 B168\
    96.124;37319 B16896.125;41321 B16896.126;41638 B16896.127;45862 B16896.128;41952 B16896.187;42\
    652 B16896.130;46410 B16896.185;46745 B16896.132;42133 B16896.133;46453 B16896.134;43129 B1689\
    6.135;46886 B16896.136;46641 B16896.188;46951 B16896.138;47391 B16896.139;47490 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-916697) 67108864, degreeTerms% "14787 1;14\
    792 -1;26368 -1;30043 -1;33513 -1;36302 -1;30140 -1;36326 -1;41399 -1;42536 -1;37370 -1;41\
    279 -1;41968 -1;42577 -1;41720 -1;45835 -1;46436 -1;46703 -1;33640 -1;41321 -1;45250 -1;45\
    862 -1;36510 -1;42652 -1;45946 -1;46745 -1;42191 -1;46453 -1;46631 -1;46886 -1;43187 -1;46\
    951 -1;47424 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14792 B16896.165;26368 B16896.166;30043 B16896.110;33513 B16896.142;36302 B16896.112;30140 B16\
    896.167;36326 B16896.114;41399 B16896.144;42536 B16896.116;37370 B16896.158;41279 B16896.118;4\
    1968 B16896.146;42577 B16896.120;41720 B16896.160;45835 B16896.122;46436 B16896.148;46703 B168\
    96.124;33640 B16896.168;41321 B16896.126;45250 B16896.150;45862 B16896.128;36510 B16896.169;42\
    652 B16896.130;45946 B16896.152;46745 B16896.132;42191 B16896.162;46453 B16896.134;46631 B1689\
    6.154;46886 B16896.136;43187 B16896.164;46951 B16896.138;47424 B16896.189;47490 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-55321) 33554432, degreeTerms% "14787 1;1479\
    1 -1;27099 -1;30081 -1;33513 -1;36302 -1;38949 -1;41369 -1;41399 -1;42536 -1;34073 -1;3645\
    6 -1;41968 -1;42577 -1;45442 -1;45897 -1;46436 -1;46703 -1;39234 -1;41638 -1;45250 -1;4586\
    2 -1;45449 -1;46410 -1;45946 -1;46745 -1;42462 -1;43129 -1;46631 -1;46886 -1;47356 -1;4739\
    1 -1;47424 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14791 B16896.165;27099 B16896.141;30081 B16896.111;33513 B16896.142;36302 B16896.112;38949 B16\
    896.143;41369 B16896.184;41399 B16896.144;42536 B16896.116;34073 B16896.145;36456 B16896.119;4\
    1968 B16896.146;42577 B16896.120;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B168\
    96.124;39234 B16896.149;41638 B16896.127;45250 B16896.150;45862 B16896.128;45449 B16896.179;46\
    410 B16896.185;45946 B16896.152;46745 B16896.132;42462 B16896.174;43129 B16896.135;46631 B1689\
    6.154;46886 B16896.136;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-52973) 4194304, degreeTerms% "14787 1;1479\
    0 -1;27113 -1;33464 -1;30140 -1;36326 -1;38949 -1;41369 -1;41399 -1;42536 -1;39244 -1;4518\
    6 -1;41720 -1;45835 -1;45442 -1;45897 -1;46436 -1;46703 -1;34082 -1;41952 -1;36510 -1;4265\
    2 -1;45449 -1;46410 -1;45946 -1;46745 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;4739\
    1 -1;47424 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14790 B16896.165;27113 B16896.171;33464 B16896.113;30140 B16896.167;36326 B16896.114;38949 B16\
    896.143;41369 B16896.184;41399 B16896.144;42536 B16896.116;39244 B16896.159;45186 B16896.121;4\
    1720 B16896.160;45835 B16896.122;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B168\
    96.124;34082 B16896.172;41952 B16896.187;36510 B16896.169;42652 B16896.130;45449 B16896.179;46\
    410 B16896.185;45946 B16896.152;46745 B16896.132;42474 B16896.176;46641 B16896.188;43187 B1689\
    6.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-84787) 16777216, degreeTerms% "14787 1;1478\
    9 -1;30524 -1;33586 -1;37370 -1;41279 -1;34073 -1;36456 -1;41968 -1;42577 -1;39244 -1;4518\
    6 -1;41720 -1;45835 -1;45442 -1;45897 -1;46436 -1;46703 -1;37606 -1;42133 -1;42191 -1;4645\
    3 -1;42462 -1;43129 -1;46631 -1;46886 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;4739\
    1 -1;47424 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14789 B16896.165;30524 B16896.157;33586 B16896.117;37370 B16896.158;41279 B16896.118;34073 B16\
    896.145;36456 B16896.119;41968 B16896.146;42577 B16896.120;39244 B16896.159;45186 B16896.121;4\
    1720 B16896.160;45835 B16896.122;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B168\
    96.124;37606 B16896.161;42133 B16896.133;42191 B16896.162;46453 B16896.134;42462 B16896.174;43\
    129 B16896.135;46631 B16896.154;46886 B16896.136;42474 B16896.176;46641 B16896.188;43187 B1689\
    6.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-116671) 8388608, degreeTerms% "14787 1;1478\
    8 -1;30539 -1;37319 -1;33640 -1;41321 -1;39234 -1;41638 -1;45250 -1;45862 -1;34082 -1;4195\
    2 -1;36510 -1;42652 -1;45449 -1;46410 -1;45946 -1;46745 -1;37606 -1;42133 -1;42191 -1;4645\
    3 -1;42462 -1;43129 -1;46631 -1;46886 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;4739\
    1 -1;47424 -1;47490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14788 B16896.165;30539 B16896.173;37319 B16896.125;33640 B16896.168;41321 B16896.126;39234 B16\
    896.149;41638 B16896.127;45250 B16896.150;45862 B16896.128;34082 B16896.172;41952 B16896.187;3\
    6510 B16896.169;42652 B16896.130;45449 B16896.179;46410 B16896.185;45946 B16896.152;46745 B168\
    96.132;37606 B16896.161;42133 B16896.133;42191 B16896.162;46453 B16896.134;42462 B16896.174;43\
    129 B16896.135;46631 B16896.154;46886 B16896.136;42474 B16896.176;46641 B16896.188;43187 B1689\
    6.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-136043) 16777216, degreeTerms% "14794 1;14800 -\
    1;26341 -1;30045 -1;30087 -1;36304 -1;33480 -1;36313 -1;41372 -1;42537 -1;33589 -1;41281 -1;36\
    461 -1;42582 -1;45191 -1;45837 -1;45901 -1;46706 -1;37355 -1;41304 -1;41660 -1;45848 -1;41965 \
    -1;42617 -1;46423 -1;46718 -1;42137 -1;46456 -1;43135 -1;46891 -1;46649 -1;46917 -1;47398 -1;4\
    7491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14800 B16896.165;26341 B16896.109;30045 B16896.110;30087 B16896.111;36304 B16896.112;33480 B16\
    896.113;36313 B16896.114;41372 B16896.115;42537 B16896.116;33589 B16896.117;41281 B16896.118;3\
    6461 B16896.119;42582 B16896.120;45191 B16896.121;45837 B16896.122;45901 B16896.123;46706 B168\
    96.124;37355 B16896.125;41304 B16896.126;41660 B16896.127;45848 B16896.128;41965 B16896.187;42\
    617 B16896.130;46423 B16896.131;46718 B16896.132;42137 B16896.133;46456 B16896.134;43135 B1689\
    6.135;46891 B16896.136;46649 B16896.137;46917 B16896.138;47398 B16896.139;47491 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-441361) 33554432, degreeTerms% "14794 1;14799 -\
    1;26350 -1;30045 -1;33470 -1;36304 -1;30107 -1;36313 -1;41383 -1;42537 -1;37321 -1;41281 -1;41\
    954 -1;42582 -1;41646 -1;45837 -1;46415 -1;46706 -1;33616 -1;41304 -1;45215 -1;45848 -1;36480 \
    -1;42617 -1;45922 -1;46718 -1;42153 -1;46456 -1;46630 -1;46891 -1;43146 -1;46917 -1;47417 -1;4\
    7491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14799 B16896.165;26350 B16896.166;30045 B16896.110;33470 B16896.142;36304 B16896.112;30107 B16\
    896.167;36313 B16896.114;41383 B16896.190;42537 B16896.116;37321 B16896.158;41281 B16896.118;4\
    1954 B16896.181;42582 B16896.120;41646 B16896.160;45837 B16896.122;46415 B16896.191;46706 B168\
    96.124;33616 B16896.168;41304 B16896.126;45215 B16896.150;45848 B16896.128;36480 B16896.169;42\
    617 B16896.130;45922 B16896.152;46718 B16896.132;42153 B16896.162;46456 B16896.134;46630 B1689\
    6.182;46891 B16896.136;43146 B16896.164;46917 B16896.138;47417 B16896.156;47491 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-54831) 67108864, degreeTerms% "14794 1;1479\
    8 -1;27100 -1;30087 -1;33470 -1;36304 -1;38950 -1;41372 -1;41383 -1;42537 -1;34069 -1;3646\
    1 -1;41954 -1;42582 -1;45441 -1;45901 -1;46415 -1;46706 -1;39255 -1;41660 -1;45215 -1;4584\
    8 -1;45451 -1;46423 -1;45922 -1;46718 -1;42455 -1;43135 -1;46630 -1;46891 -1;47357 -1;4739\
    8 -1;47417 -1;47491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14798 B16896.165;27100 B16896.141;30087 B16896.111;33470 B16896.142;36304 B16896.112;38950 B16\
    896.143;41372 B16896.115;41383 B16896.190;42537 B16896.116;34069 B16896.145;36461 B16896.119;4\
    1954 B16896.181;42582 B16896.120;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B168\
    96.124;39255 B16896.149;41660 B16896.127;45215 B16896.150;45848 B16896.128;45451 B16896.151;46\
    423 B16896.131;45922 B16896.152;46718 B16896.132;42455 B16896.174;43135 B16896.135;46630 B1689\
    6.182;46891 B16896.136;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1006159) 67108864, degreeTerms% "14794 1;14\
    797 -1;27110 -1;33480 -1;30107 -1;36313 -1;38950 -1;41372 -1;41383 -1;42537 -1;39232 -1;45\
    191 -1;41646 -1;45837 -1;45441 -1;45901 -1;46415 -1;46706 -1;34100 -1;41965 -1;36480 -1;42\
    617 -1;45451 -1;46423 -1;45922 -1;46718 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;47\
    398 -1;47417 -1;47491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14797 B16896.165;27110 B16896.171;33480 B16896.113;30107 B16896.167;36313 B16896.114;38950 B16\
    896.143;41372 B16896.115;41383 B16896.190;42537 B16896.116;39232 B16896.159;45191 B16896.121;4\
    1646 B16896.160;45837 B16896.122;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B168\
    96.124;34100 B16896.172;41965 B16896.187;36480 B16896.169;42617 B16896.130;45451 B16896.151;46\
    423 B16896.131;45922 B16896.152;46718 B16896.132;42495 B16896.176;46649 B16896.137;43146 B1689\
    6.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (652407) 67108864, degreeTerms% "14794 1;1479\
    6 -1;30520 -1;33589 -1;37321 -1;41281 -1;34069 -1;36461 -1;41954 -1;42582 -1;39232 -1;4519\
    1 -1;41646 -1;45837 -1;45441 -1;45901 -1;46415 -1;46706 -1;37603 -1;42137 -1;42153 -1;4645\
    6 -1;42455 -1;43135 -1;46630 -1;46891 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;4739\
    8 -1;47417 -1;47491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14796 B16896.165;30520 B16896.157;33589 B16896.117;37321 B16896.158;41281 B16896.118;34069 B16\
    896.145;36461 B16896.119;41954 B16896.181;42582 B16896.120;39232 B16896.159;45191 B16896.121;4\
    1646 B16896.160;45837 B16896.122;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B168\
    96.124;37603 B16896.161;42137 B16896.133;42153 B16896.162;46456 B16896.134;42455 B16896.174;43\
    135 B16896.135;46630 B16896.182;46891 B16896.136;42495 B16896.176;46649 B16896.137;43146 B1689\
    6.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-147895) 67108864, degreeTerms% "14794 1;14795 -\
    1;30569 -1;37355 -1;33616 -1;41304 -1;39255 -1;41660 -1;45215 -1;45848 -1;34100 -1;41965 -1;36\
    480 -1;42617 -1;45451 -1;46423 -1;45922 -1;46718 -1;37603 -1;42137 -1;42153 -1;46456 -1;42455 \
    -1;43135 -1;46630 -1;46891 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;47398 -1;47417 -1;4\
    7491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14795 B16896.165;30569 B16896.173;37355 B16896.125;33616 B16896.168;41304 B16896.126;39255 B16\
    896.149;41660 B16896.127;45215 B16896.150;45848 B16896.128;34100 B16896.172;41965 B16896.187;3\
    6480 B16896.169;42617 B16896.130;45451 B16896.151;46423 B16896.131;45922 B16896.152;46718 B168\
    96.132;37603 B16896.161;42137 B16896.133;42153 B16896.162;46456 B16896.134;42455 B16896.174;43\
    135 B16896.135;46630 B16896.182;46891 B16896.136;42495 B16896.176;46649 B16896.137;43146 B1689\
    6.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-93229) 67108864, degreeTerms% "14801 1;14804 -\
    1;26342 -1;30046 -1;30088 -1;36305 -2;33479 -1;41373 -1;42538 -1;33595 -1;41283 -2;36463 -1;42\
    584 -2;45194 -1;45839 -2;45902 -1;46707 -2;37351 -1;41658 -1;41961 -1;46422 -1;42141 -1;46462 \
    -1;43137 -1;46894 -2;46633 -1;47399 -1;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14804 B16896.108;26342 B16896.109;30046 B16896.110;30088 B16896.111;36305 B16896.112;33479 B16\
    896.113;36305 B16896.114;41373 B16896.115;42538 B16896.116;33595 B16896.117;41283 B16896.118;3\
    6463 B16896.119;42584 B16896.120;45194 B16896.121;45839 B16896.122;45902 B16896.123;46707 B168\
    96.124;37351 B16896.125;41283 B16896.126;41658 B16896.127;45839 B16896.128;41961 B16896.187;42\
    584 B16896.130;46422 B16896.131;46707 B16896.132;42141 B16896.133;46462 B16896.134;43137 B1689\
    6.135;46894 B16896.136;46633 B16896.188;46894 B16896.138;47399 B16896.139;47492 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-93229) 67108864, degreeTerms% "14801 1;14804 -\
    1;26342 -1;30046 -1;33479 -1;36305 -2;30088 -1;41373 -1;42538 -1;37351 -1;41283 -2;41961 -1;42\
    584 -2;41658 -1;45839 -2;46422 -1;46707 -2;33595 -1;45194 -1;36463 -1;45902 -1;42141 -1;46462 \
    -1;46633 -1;46894 -2;43137 -1;47399 -1;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14804 B16896.108;26342 B16896.109;30046 B16896.110;30088 B16896.111;36305 B16896.112;33479 B16\
    896.113;36305 B16896.114;41373 B16896.115;42538 B16896.116;33595 B16896.117;41283 B16896.118;3\
    6463 B16896.119;42584 B16896.120;45194 B16896.121;45839 B16896.122;45902 B16896.123;46707 B168\
    96.124;37351 B16896.125;41283 B16896.126;41658 B16896.127;45839 B16896.128;41961 B16896.187;42\
    584 B16896.130;46422 B16896.131;46707 B16896.132;42141 B16896.133;46462 B16896.134;43137 B1689\
    6.135;46894 B16896.136;46633 B16896.188;46894 B16896.138;47399 B16896.139;47492 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (101161) 33554432, degreeTerms% "14801 1;14803 -\
    1;27101 -1;30088 -1;33479 -1;36305 -1;38951 -1;41373 -2;42538 -1;34075 -1;36463 -1;41961 -1;42\
    584 -1;45443 -2;45902 -2;46422 -2;46707 -2;39241 -1;41658 -1;45194 -1;45839 -1;42463 -1;43137 \
    -1;46633 -1;46894 -1;47361 -1;47399 -2;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14803 B16896.108;27101 B16896.141;30088 B16896.111;33479 B16896.142;36305 B16896.112;38951 B16\
    896.143;41373 B16896.115;41373 B16896.144;42538 B16896.116;34075 B16896.145;36463 B16896.119;4\
    1961 B16896.181;42584 B16896.120;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B168\
    96.124;39241 B16896.149;41658 B16896.127;45194 B16896.150;45839 B16896.128;45443 B16896.151;46\
    422 B16896.131;45902 B16896.152;46707 B16896.132;42463 B16896.174;43137 B16896.135;46633 B1689\
    6.182;46894 B16896.136;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (101161) 33554432, degreeTerms% "14801 1;14803 -\
    1;27101 -1;33479 -1;30088 -1;36305 -1;38951 -1;41373 -2;42538 -1;39241 -1;45194 -1;41658 -1;45\
    839 -1;45443 -2;45902 -2;46422 -2;46707 -2;34075 -1;41961 -1;36463 -1;42584 -1;42463 -1;46633 \
    -1;43137 -1;46894 -1;47361 -1;47399 -2;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14803 B16896.108;27101 B16896.141;30088 B16896.111;33479 B16896.142;36305 B16896.112;38951 B16\
    896.143;41373 B16896.115;41373 B16896.144;42538 B16896.116;34075 B16896.145;36463 B16896.119;4\
    1961 B16896.181;42584 B16896.120;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B168\
    96.124;39241 B16896.149;41658 B16896.127;45194 B16896.150;45839 B16896.128;45443 B16896.151;46\
    422 B16896.131;45902 B16896.152;46707 B16896.132;42463 B16896.174;43137 B16896.135;46633 B1689\
    6.182;46894 B16896.136;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (379635) 67108864, degreeTerms% "14801 1;14802 -\
    1;30529 -1;33595 -1;37351 -1;41283 -1;34075 -1;36463 -1;41961 -1;42584 -1;39241 -1;45194 -1;41\
    658 -1;45839 -1;45443 -1;45902 -1;46422 -1;46707 -1;37608 -1;42141 -2;46462 -1;42463 -2;43137 \
    -2;46633 -2;46894 -2;47361 -1;47399 -2;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14802 B16896.108;30529 B16896.157;33595 B16896.117;37351 B16896.158;41283 B16896.118;34075 B16\
    896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;39241 B16896.159;45194 B16896.121;4\
    1658 B16896.160;45839 B16896.122;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B168\
    96.124;37608 B16896.161;42141 B16896.133;42141 B16896.162;46462 B16896.134;42463 B16896.174;43\
    137 B16896.135;46633 B16896.182;46894 B16896.136;42463 B16896.176;46633 B16896.188;43137 B1689\
    6.164;46894 B16896.138;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (379635) 67108864, degreeTerms% "14801 1;14802 -\
    1;30529 -1;37351 -1;33595 -1;41283 -1;39241 -1;41658 -1;45194 -1;45839 -1;34075 -1;41961 -1;36\
    463 -1;42584 -1;45443 -1;46422 -1;45902 -1;46707 -1;37608 -1;42141 -2;46462 -1;42463 -2;43137 \
    -2;46633 -2;46894 -2;47361 -1;47399 -2;47492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14802 B16896.108;30529 B16896.157;33595 B16896.117;37351 B16896.158;41283 B16896.118;34075 B16\
    896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;39241 B16896.159;45194 B16896.121;4\
    1658 B16896.160;45839 B16896.122;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B168\
    96.124;37608 B16896.161;42141 B16896.133;42141 B16896.162;46462 B16896.134;42463 B16896.174;43\
    137 B16896.135;46633 B16896.182;46894 B16896.136;42463 B16896.176;46633 B16896.188;43137 B1689\
    6.164;46894 B16896.138;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows17040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-337361) 33554432, degreeTerms% "14805 1;14811 -\
    1;26343 -1;30048 -1;30084 -1;36306 -1;33475 -1;36332 -1;41370 -1;42539 -1;33594 -1;41287 -1;36\
    460 -1;42580 -1;45189 -1;45840 -1;45899 -1;46709 -1;37356 -1;41338 -1;41656 -1;45869 -1;41935 \
    -1;42641 -1;46421 -1;46754 -1;42144 -1;46461 -1;43134 -1;46890 -1;46627 -1;46946 -1;47396 -1;4\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14811 B16896.165;26343 B16896.109;30048 B16896.110;30084 B16896.111;36306 B16896.112;33475 B16\
    896.113;36332 B16896.114;41370 B16896.184;42539 B16896.116;33594 B16896.117;41287 B16896.118;3\
    6460 B16896.119;42580 B16896.120;45189 B16896.121;45840 B16896.122;45899 B16896.123;46709 B168\
    96.124;37356 B16896.125;41338 B16896.126;41656 B16896.127;45869 B16896.128;41935 B16896.187;42\
    641 B16896.130;46421 B16896.185;46754 B16896.132;42144 B16896.133;46461 B16896.134;43134 B1689\
    6.135;46890 B16896.136;46627 B16896.188;46946 B16896.138;47396 B16896.139;47493 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2156895) 67108864, degreeTerms% "14805 1;14\
    810 -1;26373 -1;30048 -1;33494 -1;36306 -1;30128 -1;36332 -1;41391 -1;42539 -1;37371 -1;41\
    287 -1;41936 -1;42580 -1;41709 -1;45840 -1;46430 -1;46709 -1;33660 -1;41338 -1;45239 -1;45\
    869 -1;36507 -1;42641 -1;45936 -1;46754 -1;42216 -1;46461 -1;46623 -1;46890 -1;43183 -1;46\
    946 -1;47426 -1;47493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14810 B16896.165;26373 B16896.166;30048 B16896.110;33494 B16896.142;36306 B16896.112;30128 B16\
    896.167;36332 B16896.114;41391 B16896.190;42539 B16896.116;37371 B16896.158;41287 B16896.118;4\
    1936 B16896.146;42580 B16896.120;41709 B16896.160;45840 B16896.122;46430 B16896.191;46709 B168\
    96.124;33660 B16896.168;41338 B16896.126;45239 B16896.150;45869 B16896.128;36507 B16896.169;42\
    641 B16896.130;45936 B16896.152;46754 B16896.132;42216 B16896.162;46461 B16896.134;46623 B1689\
    6.154;46890 B16896.136;43183 B16896.164;46946 B16896.138;47426 B16896.156;47493 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-380211) 33554432, degreeTerms% "14805 1;14809 -\
    1;27067 -1;30084 -1;33494 -1;36306 -1;38916 -1;41370 -1;41391 -1;42539 -1;34051 -1;36460 -1;41\
    936 -1;42580 -1;45412 -1;45899 -1;46430 -1;46709 -1;39217 -1;41656 -1;45239 -1;45869 -1;45419 \
    -1;46421 -1;45936 -1;46754 -1;42460 -1;43134 -1;46623 -1;46890 -1;47359 -1;47396 -1;47426 -1;4\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14809 B16896.165;27067 B16896.141;30084 B16896.111;33494 B16896.142;36306 B16896.112;38916 B16\
    896.143;41370 B16896.184;41391 B16896.190;42539 B16896.116;34051 B16896.145;36460 B16896.119;4\
    1936 B16896.146;42580 B16896.120;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B168\
    96.124;39217 B16896.149;41656 B16896.127;45239 B16896.150;45869 B16896.128;45419 B16896.179;46\
    421 B16896.185;45936 B16896.152;46754 B16896.132;42460 B16896.174;43134 B16896.135;46623 B1689\
    6.154;46890 B16896.136;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1370703) 67108864, degreeTerms% "14805 1;14\
    808 -1;27071 -1;33475 -1;30128 -1;36332 -1;38916 -1;41370 -1;41391 -1;42539 -1;39215 -1;45\
    189 -1;41709 -1;45840 -1;45412 -1;45899 -1;46430 -1;46709 -1;34058 -1;41935 -1;36507 -1;42\
    641 -1;45419 -1;46421 -1;45936 -1;46754 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47\
    396 -1;47426 -1;47493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14808 B16896.165;27071 B16896.171;33475 B16896.113;30128 B16896.167;36332 B16896.114;38916 B16\
    896.143;41370 B16896.184;41391 B16896.190;42539 B16896.116;39215 B16896.159;45189 B16896.121;4\
    1709 B16896.160;45840 B16896.122;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B168\
    96.124;34058 B16896.172;41935 B16896.187;36507 B16896.169;42641 B16896.130;45419 B16896.179;46\
    421 B16896.185;45936 B16896.152;46754 B16896.132;42492 B16896.163;46627 B16896.188;43183 B1689\
    6.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-107607) 16777216, degreeTerms% "14805 1;14807 -\
    1;30528 -1;33594 -1;37371 -1;41287 -1;34051 -1;36460 -1;41936 -1;42580 -1;39215 -1;45189 -1;41\
    709 -1;45840 -1;45412 -1;45899 -1;46430 -1;46709 -1;37613 -1;42144 -1;42216 -1;46461 -1;42460 \
    -1;43134 -1;46623 -1;46890 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47396 -1;47426 -1;4\
    7493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14807 B16896.165;30528 B16896.157;33594 B16896.117;37371 B16896.158;41287 B16896.118;34051 B16\
    896.145;36460 B16896.119;41936 B16896.146;42580 B16896.120;39215 B16896.159;45189 B16896.121;4\
    1709 B16896.160;45840 B16896.122;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B168\
    96.124;37613 B16896.161;42144 B16896.133;42216 B16896.162;46461 B16896.134;42460 B16896.174;43\
    134 B16896.135;46623 B16896.154;46890 B16896.136;42492 B16896.163;46627 B16896.188;43183 B1689\
    6.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1060541) 67108864, degreeTerms% "14805 1;14\
    806 -1;30583 -1;37356 -1;33660 -1;41338 -1;39217 -1;41656 -1;45239 -1;45869 -1;34058 -1;41\
    935 -1;36507 -1;42641 -1;45419 -1;46421 -1;45936 -1;46754 -1;37613 -1;42144 -1;42216 -1;46\
    461 -1;42460 -1;43134 -1;46623 -1;46890 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47\
    396 -1;47426 -1;47493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14806 B16896.165;30583 B16896.173;37356 B16896.125;33660 B16896.168;41338 B16896.126;39217 B16\
    896.149;41656 B16896.127;45239 B16896.150;45869 B16896.128;34058 B16896.172;41935 B16896.187;3\
    6507 B16896.169;42641 B16896.130;45419 B16896.179;46421 B16896.185;45936 B16896.152;46754 B168\
    96.132;37613 B16896.161;42144 B16896.133;42216 B16896.162;46461 B16896.134;42460 B16896.174;43\
    134 B16896.135;46623 B16896.154;46890 B16896.136;42492 B16896.163;46627 B16896.188;43183 B1689\
    6.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-341723) 67108864, degreeTerms% "14812 1;14818 -\
    1;26344 -1;30049 -1;30085 -1;36307 -1;33481 -1;36335 -1;41371 -1;42541 -1;33593 -1;41288 -1;36\
    459 -1;42581 -1;45195 -1;45841 -1;45900 -1;46710 -1;37352 -1;41336 -1;41654 -1;45871 -1;41962 \
    -1;42661 -1;46424 -1;46758 -1;42140 -1;46460 -1;43132 -1;46889 -1;46653 -1;46955 -1;47397 -1;4\
    7494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14818 B16896.165;26344 B16896.109;30049 B16896.110;30085 B16896.111;36307 B16896.112;33481 B16\
    896.113;36335 B16896.114;41371 B16896.184;42541 B16896.116;33593 B16896.117;41288 B16896.118;3\
    6459 B16896.119;42581 B16896.120;45195 B16896.121;45841 B16896.122;45900 B16896.123;46710 B168\
    96.124;37352 B16896.125;41336 B16896.126;41654 B16896.127;45871 B16896.128;41962 B16896.187;42\
    661 B16896.130;46424 B16896.185;46758 B16896.132;42140 B16896.133;46460 B16896.134;43132 B1689\
    6.135;46889 B16896.136;46653 B16896.188;46955 B16896.138;47397 B16896.139;47494 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-630207) 67108864, degreeTerms% "14812 1;14817 -\
    1;26375 -1;30049 -1;33500 -1;36307 -1;30143 -1;36335 -1;41401 -1;42541 -1;37372 -1;41288 -1;41\
    945 -1;42581 -1;41721 -1;45841 -1;46438 -1;46710 -1;33646 -1;41336 -1;45232 -1;45871 -1;36513 \
    -1;42661 -1;45950 -1;46758 -1;42198 -1;46460 -1;46612 -1;46889 -1;43190 -1;46955 -1;47430 -1;4\
    7494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14817 B16896.165;26375 B16896.166;30049 B16896.110;33500 B16896.142;36307 B16896.112;30143 B16\
    896.167;36335 B16896.114;41401 B16896.190;42541 B16896.116;37372 B16896.158;41288 B16896.118;4\
    1945 B16896.181;42581 B16896.120;41721 B16896.160;45841 B16896.122;46438 B16896.148;46710 B168\
    96.124;33646 B16896.168;41336 B16896.126;45232 B16896.150;45871 B16896.128;36513 B16896.169;42\
    661 B16896.130;45950 B16896.152;46758 B16896.132;42198 B16896.162;46460 B16896.134;46612 B1689\
    6.182;46889 B16896.136;43190 B16896.164;46955 B16896.138;47430 B16896.189;47494 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-213145) 67108864, degreeTerms% "14812 1;14816 -\
    1;27076 -1;30085 -1;33500 -1;36307 -1;38934 -1;41371 -1;41401 -1;42541 -1;34041 -1;36459 -1;41\
    945 -1;42581 -1;45423 -1;45900 -1;46438 -1;46710 -1;39196 -1;41654 -1;45232 -1;45871 -1;45439 \
    -1;46424 -1;45950 -1;46758 -1;42458 -1;43132 -1;46612 -1;46889 -1;47358 -1;47397 -1;47430 -1;4\
    7494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14816 B16896.165;27076 B16896.141;30085 B16896.111;33500 B16896.142;36307 B16896.112;38934 B16\
    896.143;41371 B16896.184;41401 B16896.190;42541 B16896.116;34041 B16896.145;36459 B16896.119;4\
    1945 B16896.181;42581 B16896.120;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B168\
    96.124;39196 B16896.149;41654 B16896.127;45232 B16896.150;45871 B16896.128;45439 B16896.179;46\
    424 B16896.185;45950 B16896.152;46758 B16896.132;42458 B16896.153;43132 B16896.135;46612 B1689\
    6.182;46889 B16896.136;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1062399) 67108864, degreeTerms% "14812 1;14\
    815 -1;27116 -1;33481 -1;30143 -1;36335 -1;38934 -1;41371 -1;41401 -1;42541 -1;39245 -1;45\
    195 -1;41721 -1;45841 -1;45423 -1;45900 -1;46438 -1;46710 -1;34088 -1;41962 -1;36513 -1;42\
    661 -1;45439 -1;46424 -1;45950 -1;46758 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;47\
    397 -1;47430 -1;47494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14815 B16896.165;27116 B16896.171;33481 B16896.113;30143 B16896.167;36335 B16896.114;38934 B16\
    896.143;41371 B16896.184;41401 B16896.190;42541 B16896.116;39245 B16896.159;45195 B16896.121;4\
    1721 B16896.160;45841 B16896.122;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B168\
    96.124;34088 B16896.172;41962 B16896.187;36513 B16896.169;42661 B16896.130;45439 B16896.179;46\
    424 B16896.185;45950 B16896.152;46758 B16896.132;42483 B16896.176;46653 B16896.188;43190 B1689\
    6.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-12099) 2097152, degreeTerms% "14812 1;1481\
    4 -1;30527 -1;33593 -1;37372 -1;41288 -1;34041 -1;36459 -1;41945 -1;42581 -1;39245 -1;4519\
    5 -1;41721 -1;45841 -1;45423 -1;45900 -1;46438 -1;46710 -1;37607 -1;42140 -1;42198 -1;4646\
    0 -1;42458 -1;43132 -1;46612 -1;46889 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;4739\
    7 -1;47430 -1;47494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14814 B16896.165;30527 B16896.157;33593 B16896.117;37372 B16896.158;41288 B16896.118;34041 B16\
    896.145;36459 B16896.119;41945 B16896.181;42581 B16896.120;39245 B16896.159;45195 B16896.121;4\
    1721 B16896.160;45841 B16896.122;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B168\
    96.124;37607 B16896.161;42140 B16896.133;42198 B16896.162;46460 B16896.134;42458 B16896.153;43\
    132 B16896.135;46612 B16896.182;46889 B16896.136;42483 B16896.176;46653 B16896.188;43190 B1689\
    6.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (7365) 4194304, degreeTerms% "14812 1;14813 \
    -1;30548 -1;37352 -1;33646 -1;41336 -1;39196 -1;41654 -1;45232 -1;45871 -1;34088 -1;41962 \
    -1;36513 -1;42661 -1;45439 -1;46424 -1;45950 -1;46758 -1;37607 -1;42140 -1;42198 -1;46460 \
    -1;42458 -1;43132 -1;46612 -1;46889 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;47397 \
    -1;47430 -1;47494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14813 B16896.165;30548 B16896.173;37352 B16896.125;33646 B16896.168;41336 B16896.126;39196 B16\
    896.149;41654 B16896.127;45232 B16896.150;45871 B16896.128;34088 B16896.172;41962 B16896.187;3\
    6513 B16896.169;42661 B16896.130;45439 B16896.179;46424 B16896.185;45950 B16896.152;46758 B168\
    96.132;37607 B16896.161;42140 B16896.133;42198 B16896.162;46460 B16896.134;42458 B16896.153;43\
    132 B16896.135;46612 B16896.182;46889 B16896.136;42483 B16896.176;46653 B16896.188;43190 B1689\
    6.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1134023) 67108864, degreeTerms% "14819 1;1\
    4825 -1;26345 -1;30050 -1;30089 -1;36308 -1;33476 -1;36333 -1;41372 -1;42543 -1;33590 -1;4\
    1285 -1;36462 -1;42586 -1;45188 -1;45842 -1;45903 -1;46713 -1;37357 -1;41339 -1;41661 -1;4\
    5870 -1;41943 -1;42647 -1;46423 -1;46755 -1;42138 -1;46458 -1;43136 -1;46892 -1;46619 -1;4\
    6941 -1;47400 -1;47495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14825 B16896.165;26345 B16896.109;30050 B16896.110;30089 B16896.111;36308 B16896.112;33476 B16\
    896.113;36333 B16896.114;41372 B16896.184;42543 B16896.116;33590 B16896.117;41285 B16896.118;3\
    6462 B16896.119;42586 B16896.120;45188 B16896.121;45842 B16896.122;45903 B16896.123;46713 B168\
    96.124;37357 B16896.125;41339 B16896.126;41661 B16896.127;45870 B16896.128;41943 B16896.187;42\
    647 B16896.130;46423 B16896.185;46755 B16896.132;42138 B16896.133;46458 B16896.134;43136 B1689\
    6.135;46892 B16896.136;46619 B16896.188;46941 B16896.138;47400 B16896.139;47495 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2083809) 67108864, degreeTerms% "14819 1;1\
    4824 -1;26374 -1;30050 -1;33514 -1;36308 -1;30133 -1;36333 -1;41397 -1;42543 -1;37367 -1;4\
    1285 -1;41967 -1;42586 -1;41696 -1;45842 -1;46440 -1;46713 -1;33658 -1;41339 -1;45260 -1;4\
    5870 -1;36501 -1;42647 -1;45942 -1;46755 -1;42209 -1;46458 -1;46632 -1;46892 -1;43171 -1;4\
    6941 -1;47429 -1;47495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14824 B16896.165;26374 B16896.166;30050 B16896.110;33514 B16896.142;36308 B16896.112;30133 B16\
    896.167;36333 B16896.114;41397 B16896.190;42543 B16896.116;37367 B16896.158;41285 B16896.118;4\
    1967 B16896.181;42586 B16896.120;41696 B16896.160;45842 B16896.122;46440 B16896.148;46713 B168\
    96.124;33658 B16896.168;41339 B16896.126;45260 B16896.150;45870 B16896.128;36501 B16896.169;42\
    647 B16896.130;45942 B16896.152;46755 B16896.132;42209 B16896.162;46458 B16896.134;46632 B1689\
    6.182;46892 B16896.136;43171 B16896.164;46941 B16896.138;47429 B16896.156;47495 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1471313) 67108864, degreeTerms% "14819 1;1\
    4823 -1;27102 -1;30089 -1;33514 -1;36308 -1;38937 -1;41372 -1;41397 -1;42543 -1;34070 -1;3\
    6462 -1;41967 -1;42586 -1;45432 -1;45903 -1;46440 -1;46713 -1;39256 -1;41661 -1;45260 -1;4\
    5870 -1;45430 -1;46423 -1;45942 -1;46755 -1;42456 -1;43136 -1;46632 -1;46892 -1;47355 -1;4\
    7400 -1;47429 -1;47495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14823 B16896.165;27102 B16896.141;30089 B16896.111;33514 B16896.142;36308 B16896.112;38937 B16\
    896.170;41372 B16896.184;41397 B16896.190;42543 B16896.116;34070 B16896.145;36462 B16896.119;4\
    1967 B16896.181;42586 B16896.120;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B168\
    96.124;39256 B16896.149;41661 B16896.127;45260 B16896.150;45870 B16896.128;45430 B16896.179;46\
    423 B16896.185;45942 B16896.152;46755 B16896.132;42456 B16896.174;43136 B16896.135;46632 B1689\
    6.182;46892 B16896.136;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-42587) 1048576, degreeTerms% "14819 1;1482\
    2 -1;27080 -1;33476 -1;30133 -1;36333 -1;38937 -1;41372 -1;41397 -1;42543 -1;39194 -1;4518\
    8 -1;41696 -1;45842 -1;45432 -1;45903 -1;46440 -1;46713 -1;34048 -1;41943 -1;36501 -1;4264\
    7 -1;45430 -1;46423 -1;45942 -1;46755 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;4740\
    0 -1;47429 -1;47495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14822 B16896.165;27080 B16896.171;33476 B16896.113;30133 B16896.167;36333 B16896.114;38937 B16\
    896.170;41372 B16896.184;41397 B16896.190;42543 B16896.116;39194 B16896.159;45188 B16896.121;4\
    1696 B16896.160;45842 B16896.122;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B168\
    96.124;34048 B16896.172;41943 B16896.187;36501 B16896.169;42647 B16896.130;45430 B16896.179;46\
    423 B16896.185;45942 B16896.152;46755 B16896.132;42465 B16896.163;46619 B16896.188;43171 B1689\
    6.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-241275) 16777216, degreeTerms% "14819 1;14821 -\
    1;30521 -1;33590 -1;37367 -1;41285 -1;34070 -1;36462 -1;41967 -1;42586 -1;39194 -1;45188 -1;41\
    696 -1;45842 -1;45432 -1;45903 -1;46440 -1;46713 -1;37604 -1;42138 -1;42209 -1;46458 -1;42456 \
    -1;43136 -1;46632 -1;46892 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;47400 -1;47429 -1;4\
    7495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14821 B16896.165;30521 B16896.157;33590 B16896.117;37367 B16896.158;41285 B16896.118;34070 B16\
    896.145;36462 B16896.119;41967 B16896.181;42586 B16896.120;39194 B16896.159;45188 B16896.121;4\
    1696 B16896.160;45842 B16896.122;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B168\
    96.124;37604 B16896.161;42138 B16896.133;42209 B16896.162;46458 B16896.134;42456 B16896.174;43\
    136 B16896.135;46632 B16896.182;46892 B16896.136;42465 B16896.163;46619 B16896.188;43171 B1689\
    6.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2513019) 67108864, degreeTerms% "14819 1;14\
    820 -1;30581 -1;37357 -1;33658 -1;41339 -1;39256 -1;41661 -1;45260 -1;45870 -1;34048 -1;41\
    943 -1;36501 -1;42647 -1;45430 -1;46423 -1;45942 -1;46755 -1;37604 -1;42138 -1;42209 -1;46\
    458 -1;42456 -1;43136 -1;46632 -1;46892 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;47\
    400 -1;47429 -1;47495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14820 B16896.165;30581 B16896.173;37357 B16896.125;33658 B16896.168;41339 B16896.126;39256 B16\
    896.149;41661 B16896.127;45260 B16896.150;45870 B16896.128;34048 B16896.172;41943 B16896.187;3\
    6501 B16896.169;42647 B16896.130;45430 B16896.179;46423 B16896.185;45942 B16896.152;46755 B168\
    96.132;37604 B16896.161;42138 B16896.133;42209 B16896.162;46458 B16896.134;42456 B16896.174;43\
    136 B16896.135;46632 B16896.182;46892 B16896.136;42465 B16896.163;46619 B16896.188;43171 B1689\
    6.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-734617) 67108864, degreeTerms% "14826 1;14832 -\
    1;26346 -1;30051 -1;30100 -1;36309 -1;33463 -1;36325 -1;41374 -1;42544 -1;33607 -1;41300 -1;36\
    473 -1;42610 -1;45207 -1;45845 -1;45917 -1;46714 -1;37316 -1;41319 -1;41637 -1;45860 -1;41950 \
    -1;42650 -1;46408 -1;46744 -1;42145 -1;46472 -1;43138 -1;46909 -1;46635 -1;46947 -1;47411 -1;4\
    7496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14832 B16896.165;26346 B16896.109;30051 B16896.110;30100 B16896.111;36309 B16896.112;33463 B16\
    896.113;36325 B16896.114;41374 B16896.184;42544 B16896.116;33607 B16896.117;41300 B16896.118;3\
    6473 B16896.119;42610 B16896.120;45207 B16896.121;45845 B16896.122;45917 B16896.123;46714 B168\
    96.124;37316 B16896.125;41319 B16896.126;41637 B16896.127;45860 B16896.128;41950 B16896.187;42\
    650 B16896.130;46408 B16896.185;46744 B16896.132;42145 B16896.133;46472 B16896.134;43138 B1689\
    6.135;46909 B16896.136;46635 B16896.188;46947 B16896.138;47411 B16896.139;47496 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-76593) 8388608, degreeTerms% "14826 1;1483\
    1 -1;26367 -1;30051 -1;33515 -1;36309 -1;30139 -1;36325 -1;41398 -1;42544 -1;37388 -1;4130\
    0 -1;41973 -1;42610 -1;41725 -1;45845 -1;46442 -1;46714 -1;33634 -1;41319 -1;45247 -1;4586\
    0 -1;36508 -1;42650 -1;45945 -1;46744 -1;42187 -1;46472 -1;46644 -1;46909 -1;43184 -1;4694\
    7 -1;47423 -1;47496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14831 B16896.165;26367 B16896.166;30051 B16896.110;33515 B16896.142;36309 B16896.112;30139 B16\
    896.167;36325 B16896.114;41398 B16896.144;42544 B16896.116;37388 B16896.158;41300 B16896.118;4\
    1973 B16896.146;42610 B16896.120;41725 B16896.160;45845 B16896.122;46442 B16896.148;46714 B168\
    96.124;33634 B16896.168;41319 B16896.126;45247 B16896.150;45860 B16896.128;36508 B16896.169;42\
    650 B16896.130;45945 B16896.152;46744 B16896.132;42187 B16896.162;46472 B16896.134;46644 B1689\
    6.154;46909 B16896.136;43184 B16896.164;46947 B16896.138;47423 B16896.189;47496 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-282839) 33554432, degreeTerms% "14826 1;14830 -\
    1;27108 -1;30100 -1;33515 -1;36309 -1;38952 -1;41374 -1;41398 -1;42544 -1;34098 -1;36473 -1;41\
    973 -1;42610 -1;45450 -1;45917 -1;46442 -1;46714 -1;39231 -1;41637 -1;45247 -1;45860 -1;45444 \
    -1;46408 -1;45945 -1;46744 -1;42494 -1;43138 -1;46644 -1;46909 -1;47362 -1;47411 -1;47423 -1;4\
    7496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14830 B16896.165;27108 B16896.141;30100 B16896.111;33515 B16896.142;36309 B16896.112;38952 B16\
    896.143;41374 B16896.184;41398 B16896.144;42544 B16896.116;34098 B16896.145;36473 B16896.119;4\
    1973 B16896.146;42610 B16896.120;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B168\
    96.124;39231 B16896.149;41637 B16896.127;45247 B16896.150;45860 B16896.128;45444 B16896.179;46\
    408 B16896.185;45945 B16896.152;46744 B16896.132;42494 B16896.153;43138 B16896.135;46644 B1689\
    6.154;46909 B16896.136;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-534785) 67108864, degreeTerms% "14826 1;14829 -\
    1;27112 -1;33463 -1;30139 -1;36325 -1;38952 -1;41374 -1;41398 -1;42544 -1;39264 -1;45207 -1;41\
    725 -1;45845 -1;45450 -1;45917 -1;46442 -1;46714 -1;34076 -1;41950 -1;36508 -1;42650 -1;45444 \
    -1;46408 -1;45945 -1;46744 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;4\
    7496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14829 B16896.165;27112 B16896.171;33463 B16896.113;30139 B16896.167;36325 B16896.114;38952 B16\
    896.143;41374 B16896.184;41398 B16896.144;42544 B16896.116;39264 B16896.159;45207 B16896.121;4\
    1725 B16896.160;45845 B16896.122;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B168\
    96.124;34076 B16896.172;41950 B16896.187;36508 B16896.169;42650 B16896.130;45444 B16896.179;46\
    408 B16896.185;45945 B16896.152;46744 B16896.132;42467 B16896.176;46635 B16896.188;43184 B1689\
    6.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-206345) 33554432, degreeTerms% "14826 1;14828 -\
    1;30564 -1;33607 -1;37388 -1;41300 -1;34098 -1;36473 -1;41973 -1;42610 -1;39264 -1;45207 -1;41\
    725 -1;45845 -1;45450 -1;45917 -1;46442 -1;46714 -1;37614 -1;42145 -1;42187 -1;46472 -1;42494 \
    -1;43138 -1;46644 -1;46909 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;4\
    7496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14828 B16896.165;30564 B16896.157;33607 B16896.117;37388 B16896.158;41300 B16896.118;34098 B16\
    896.145;36473 B16896.119;41973 B16896.146;42610 B16896.120;39264 B16896.159;45207 B16896.121;4\
    1725 B16896.160;45845 B16896.122;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B168\
    96.124;37614 B16896.177;42145 B16896.133;42187 B16896.162;46472 B16896.134;42494 B16896.153;43\
    138 B16896.135;46644 B16896.154;46909 B16896.136;42467 B16896.176;46635 B16896.188;43184 B1689\
    6.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-105905) 33554432, degreeTerms% "14826 1;14827 -\
    1;30530 -1;37316 -1;33634 -1;41319 -1;39231 -1;41637 -1;45247 -1;45860 -1;34076 -1;41950 -1;36\
    508 -1;42650 -1;45444 -1;46408 -1;45945 -1;46744 -1;37614 -1;42145 -1;42187 -1;46472 -1;42494 \
    -1;43138 -1;46644 -1;46909 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;4\
    7496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14827 B16896.165;30530 B16896.173;37316 B16896.125;33634 B16896.168;41319 B16896.126;39231 B16\
    896.149;41637 B16896.127;45247 B16896.150;45860 B16896.128;34076 B16896.172;41950 B16896.187;3\
    6508 B16896.169;42650 B16896.130;45444 B16896.179;46408 B16896.185;45945 B16896.152;46744 B168\
    96.132;37614 B16896.177;42145 B16896.133;42187 B16896.162;46472 B16896.134;42494 B16896.153;43\
    138 B16896.135;46644 B16896.154;46909 B16896.136;42467 B16896.176;46635 B16896.188;43184 B1689\
    6.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (706155) 67108864, degreeTerms% "14833 1;1483\
    6 -1;26349 -1;30053 -1;30106 -1;36312 -2;33471 -1;41382 -1;42545 -1;33610 -1;41302 -2;3647\
    8 -1;42615 -2;45212 -1;45847 -2;45921 -1;46717 -2;37325 -1;41648 -1;41958 -1;46416 -1;4214\
    9 -1;46475 -1;43144 -1;46914 -2;46639 -1;47416 -1;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14836 B16896.108;26349 B16896.109;30053 B16896.110;30106 B16896.111;36312 B16896.112;33471 B16\
    896.113;36312 B16896.114;41382 B16896.184;42545 B16896.116;33610 B16896.117;41302 B16896.118;3\
    6478 B16896.119;42615 B16896.120;45212 B16896.121;45847 B16896.122;45921 B16896.123;46717 B168\
    96.124;37325 B16896.125;41302 B16896.126;41648 B16896.127;45847 B16896.128;41958 B16896.187;42\
    615 B16896.130;46416 B16896.185;46717 B16896.132;42149 B16896.133;46475 B16896.134;43144 B1689\
    6.135;46914 B16896.136;46639 B16896.188;46914 B16896.138;47416 B16896.139;47497 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (706155) 67108864, degreeTerms% "14833 1;1483\
    6 -1;26349 -1;30053 -1;33471 -1;36312 -2;30106 -1;41382 -1;42545 -1;37325 -1;41302 -2;4195\
    8 -1;42615 -2;41648 -1;45847 -2;46416 -1;46717 -2;33610 -1;45212 -1;36478 -1;45921 -1;4214\
    9 -1;46475 -1;46639 -1;46914 -2;43144 -1;47416 -1;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14836 B16896.108;26349 B16896.109;30053 B16896.110;30106 B16896.111;36312 B16896.112;33471 B16\
    896.113;36312 B16896.114;41382 B16896.184;42545 B16896.116;33610 B16896.117;41302 B16896.118;3\
    6478 B16896.119;42615 B16896.120;45212 B16896.121;45847 B16896.122;45921 B16896.123;46717 B168\
    96.124;37325 B16896.125;41302 B16896.126;41648 B16896.127;45847 B16896.128;41958 B16896.187;42\
    615 B16896.130;46416 B16896.185;46717 B16896.132;42149 B16896.133;46475 B16896.134;43144 B1689\
    6.135;46914 B16896.136;46639 B16896.188;46914 B16896.138;47416 B16896.139;47497 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4385725) 33554432, degreeTerms% "14833 1;1\
    4835 -1;27109 -1;30106 -1;33471 -1;36312 -1;38953 -1;41382 -2;42545 -1;34080 -1;36478 -1;4\
    1958 -1;42615 -1;45448 -2;45921 -2;46416 -2;46717 -2;39237 -1;41648 -1;45212 -1;45847 -1;4\
    2473 -1;43144 -1;46639 -1;46914 -1;47364 -1;47416 -2;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14835 B16896.108;27109 B16896.141;30106 B16896.111;33471 B16896.142;36312 B16896.112;38953 B16\
    896.143;41382 B16896.184;41382 B16896.190;42545 B16896.116;34080 B16896.145;36478 B16896.119;4\
    1958 B16896.181;42615 B16896.120;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B168\
    96.124;39237 B16896.149;41648 B16896.127;45212 B16896.150;45847 B16896.128;45448 B16896.179;46\
    416 B16896.185;45921 B16896.152;46717 B16896.132;42473 B16896.174;43144 B16896.135;46639 B1689\
    6.182;46914 B16896.136;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4385725) 33554432, degreeTerms% "14833 1;1\
    4835 -1;27109 -1;33471 -1;30106 -1;36312 -1;38953 -1;41382 -2;42545 -1;39237 -1;45212 -1;4\
    1648 -1;45847 -1;45448 -2;45921 -2;46416 -2;46717 -2;34080 -1;41958 -1;36478 -1;42615 -1;4\
    2473 -1;46639 -1;43144 -1;46914 -1;47364 -1;47416 -2;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14835 B16896.108;27109 B16896.141;30106 B16896.111;33471 B16896.142;36312 B16896.112;38953 B16\
    896.143;41382 B16896.184;41382 B16896.190;42545 B16896.116;34080 B16896.145;36478 B16896.119;4\
    1958 B16896.181;42615 B16896.120;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B168\
    96.124;39237 B16896.149;41648 B16896.127;45212 B16896.150;45847 B16896.128;45448 B16896.179;46\
    416 B16896.185;45921 B16896.152;46717 B16896.132;42473 B16896.174;43144 B16896.135;46639 B1689\
    6.182;46914 B16896.136;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (480085) 67108864, degreeTerms% "14833 1;14834 -\
    1;30534 -1;33610 -1;37325 -1;41302 -1;34080 -1;36478 -1;41958 -1;42615 -1;39237 -1;45212 -1;41\
    648 -1;45847 -1;45448 -1;45921 -1;46416 -1;46717 -1;37617 -1;42149 -2;46475 -1;42473 -2;43144 \
    -2;46639 -2;46914 -2;47364 -1;47416 -2;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14834 B16896.108;30534 B16896.157;33610 B16896.117;37325 B16896.158;41302 B16896.118;34080 B16\
    896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;39237 B16896.159;45212 B16896.121;4\
    1648 B16896.160;45847 B16896.122;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B168\
    96.124;37617 B16896.161;42149 B16896.133;42149 B16896.162;46475 B16896.134;42473 B16896.174;43\
    144 B16896.135;46639 B16896.182;46914 B16896.136;42473 B16896.176;46639 B16896.188;43144 B1689\
    6.164;46914 B16896.138;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (480085) 67108864, degreeTerms% "14833 1;14834 -\
    1;30534 -1;37325 -1;33610 -1;41302 -1;39237 -1;41648 -1;45212 -1;45847 -1;34080 -1;41958 -1;36\
    478 -1;42615 -1;45448 -1;46416 -1;45921 -1;46717 -1;37617 -1;42149 -2;46475 -1;42473 -2;43144 \
    -2;46639 -2;46914 -2;47364 -1;47416 -2;47497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14834 B16896.108;30534 B16896.157;33610 B16896.117;37325 B16896.158;41302 B16896.118;34080 B16\
    896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;39237 B16896.159;45212 B16896.121;4\
    1648 B16896.160;45847 B16896.122;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B168\
    96.124;37617 B16896.161;42149 B16896.133;42149 B16896.162;46475 B16896.134;42473 B16896.174;43\
    144 B16896.135;46639 B16896.182;46914 B16896.136;42473 B16896.176;46639 B16896.188;43144 B1689\
    6.164;46914 B16896.138;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-553073) 16777216, degreeTerms% "14837 1;14\
    843 -1;26351 -1;30055 -1;30103 -1;36315 -1;33466 -1;36327 -1;41376 -1;42546 -1;33615 -1;41\
    308 -1;36477 -1;42613 -1;45210 -1;45849 -1;45919 -1;46720 -1;37326 -1;41325 -1;41644 -1;45\
    863 -1;41934 -1;42639 -1;46411 -1;46747 -1;42156 -1;46480 -1;43143 -1;46913 -1;46624 -1;46\
    943 -1;47414 -1;47498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14843 B16896.165;26351 B16896.109;30055 B16896.110;30103 B16896.111;36315 B16896.112;33466 B16\
    896.113;36327 B16896.114;41376 B16896.184;42546 B16896.116;33615 B16896.117;41308 B16896.118;3\
    6477 B16896.119;42613 B16896.120;45210 B16896.121;45849 B16896.122;45919 B16896.123;46720 B168\
    96.124;37326 B16896.125;41325 B16896.126;41644 B16896.127;45863 B16896.128;41934 B16896.187;42\
    639 B16896.130;46411 B16896.185;46747 B16896.132;42156 B16896.133;46480 B16896.134;43143 B1689\
    6.135;46913 B16896.136;46624 B16896.188;46943 B16896.138;47414 B16896.139;47498 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1656131) 33554432, degreeTerms% "14837 1;1\
    4842 -1;26369 -1;30055 -1;33495 -1;36315 -1;30127 -1;36327 -1;41390 -1;42546 -1;37389 -1;4\
    1308 -1;41938 -1;42613 -1;41711 -1;45849 -1;46431 -1;46720 -1;33639 -1;41325 -1;45236 -1;4\
    5863 -1;36504 -1;42639 -1;45935 -1;46747 -1;42194 -1;46480 -1;46625 -1;46913 -1;43181 -1;4\
    6943 -1;47425 -1;47498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14842 B16896.165;26369 B16896.166;30055 B16896.110;33495 B16896.142;36315 B16896.112;30127 B16\
    896.167;36327 B16896.114;41390 B16896.190;42546 B16896.116;37389 B16896.158;41308 B16896.118;4\
    1938 B16896.146;42613 B16896.120;41711 B16896.160;45849 B16896.122;46431 B16896.191;46720 B168\
    96.124;33639 B16896.168;41325 B16896.126;45236 B16896.150;45863 B16896.128;36504 B16896.169;42\
    639 B16896.130;45935 B16896.152;46747 B16896.132;42194 B16896.162;46480 B16896.134;46625 B1689\
    6.154;46913 B16896.136;43181 B16896.164;46943 B16896.138;47425 B16896.156;47498 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17072
end
end

/- ENReplay.Batches.Degree.B0267 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-234157) 16777216, degreeTerms% "14837 1;14841 -\
    1;27069 -1;30103 -1;33495 -1;36315 -1;38917 -1;41376 -1;41390 -1;42546 -1;34056 -1;36477 -1;41\
    938 -1;42613 -1;45418 -1;45919 -1;46431 -1;46720 -1;39214 -1;41644 -1;45236 -1;45863 -1;45413 \
    -1;46411 -1;45935 -1;46747 -1;42489 -1;43143 -1;46625 -1;46913 -1;47365 -1;47414 -1;47425 -1;4\
    7498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14841 B17088.0;27069 B17088.1;30103 B17088.2;33495 B17088.3;36315 B17088.4;38917 B17088.5;4137\
    6 B17088.6;41390 B17088.7;42546 B17088.8;34056 B17088.9;36477 B17088.10;41938 B17088.11;42613 \
    B17088.12;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.16;39214 B17088.17;4164\
    4 B17088.18;45236 B17088.19;45863 B17088.20;45413 B17088.21;46411 B17088.22;45935 B17088.23;46\
    747 B17088.24;42489 B17088.25;43143 B17088.26;46625 B17088.27;46913 B17088.28;47365 B17088.29;\
    47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1790239) 33554432, degreeTerms% "14837 1;14\
    840 -1;27070 -1;33466 -1;30127 -1;36327 -1;38917 -1;41376 -1;41390 -1;42546 -1;39220 -1;45\
    210 -1;41711 -1;45849 -1;45418 -1;45919 -1;46431 -1;46720 -1;34052 -1;41934 -1;36504 -1;42\
    639 -1;45413 -1;46411 -1;45935 -1;46747 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;47\
    414 -1;47425 -1;47498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14840 B17088.0;27070 B17088.33;33466 B17088.34;30127 B17088.35;36327 B17088.36;38917 B170\
      88.5;41376 B17088.6;41390 B17088.7;42546 B17088.8;39220 B17088.37;45210 B17088.38;41711 \
      B17088.39;45849 B17088.40;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.1\
      6;34052 B17088.41;41934 B17088.42;36504 B17088.43;42639 B17088.44;45413 B17088.21;46411 \
      B17088.22;45935 B17088.23;46747 B17088.24;42471 B17088.45;46624 B17088.46;43181 B17088.4\
      7;46943 B17088.48;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-345395) 67108864, degreeTerms% "14837 1;14839 -\
    1;30568 -1;33615 -1;37389 -1;41308 -1;34056 -1;36477 -1;41938 -1;42613 -1;39220 -1;45210 -1;41\
    711 -1;45849 -1;45418 -1;45919 -1;46431 -1;46720 -1;37623 -1;42156 -1;42194 -1;46480 -1;42489 \
    -1;43143 -1;46625 -1;46913 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;47414 -1;47425 -1;4\
    7498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14839 B17088.0;30568 B17088.49;33615 B17088.50;37389 B17088.51;41308 B17088.52;34056 B17088.9;\
    36477 B17088.10;41938 B17088.11;42613 B17088.12;39220 B17088.37;45210 B17088.38;41711 B17088.3\
    9;45849 B17088.40;45418 B17088.13;45919 B17088.14;46431 B17088.15;46720 B17088.16;37623 B17088\
    .53;42156 B17088.54;42194 B17088.55;46480 B17088.56;42489 B17088.25;43143 B17088.26;46625 B170\
    88.27;46913 B17088.28;42471 B17088.45;46624 B17088.46;43181 B17088.47;46943 B17088.48;47365 B1\
    7088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-127633) 2097152, degreeTerms% "14837 1;1483\
    8 -1;30538 -1;37326 -1;33639 -1;41325 -1;39214 -1;41644 -1;45236 -1;45863 -1;34052 -1;4193\
    4 -1;36504 -1;42639 -1;45413 -1;46411 -1;45935 -1;46747 -1;37623 -1;42156 -1;42194 -1;4648\
    0 -1;42489 -1;43143 -1;46625 -1;46913 -1;42471 -1;46624 -1;43181 -1;46943 -1;47365 -1;4741\
    4 -1;47425 -1;47498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14838 B17088.0;30538 B17088.57;37326 B17088.58;33639 B17088.59;41325 B17088.60;39214 B170\
      88.17;41644 B17088.18;45236 B17088.19;45863 B17088.20;34052 B17088.41;41934 B17088.42;36\
      504 B17088.43;42639 B17088.44;45413 B17088.21;46411 B17088.22;45935 B17088.23;46747 B170\
      88.24;37623 B17088.53;42156 B17088.54;42194 B17088.55;46480 B17088.56;42489 B17088.25;43\
      143 B17088.26;46625 B17088.27;46913 B17088.28;42471 B17088.45;46624 B17088.46;43181 B170\
      88.47;46943 B17088.48;47365 B17088.29;47414 B17088.30;47425 B17088.31;47498 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-263583) 16777216, degreeTerms% "14844 1;14850 -\
    1;26352 -1;30056 -1;30104 -1;36316 -1;33472 -1;36329 -1;41378 -1;42548 -1;33614 -1;41309 -1;36\
    476 -1;42614 -1;45216 -1;45850 -1;45920 -1;46721 -1;37322 -1;41323 -1;41642 -1;45865 -1;41955 \
    -1;42654 -1;46417 -1;46751 -1;42152 -1;46479 -1;43141 -1;46912 -1;46637 -1;46949 -1;47415 -1;4\
    7499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14850 B17088.0;26352 B17088.61;30056 B17088.62;30104 B17088.2;36316 B17088.4;33472 B17088\
      .34;36329 B17088.36;41378 B17088.6;42548 B17088.8;33614 B17088.50;41309 B17088.52;36476 \
      B17088.10;42614 B17088.12;45216 B17088.38;45850 B17088.40;45920 B17088.14;46721 B17088.1\
      6;37322 B17088.58;41323 B17088.60;41642 B17088.18;45865 B17088.20;41955 B17088.42;42654 \
      B17088.44;46417 B17088.22;46751 B17088.24;42152 B17088.54;46479 B17088.56;43141 B17088.2\
      6;46912 B17088.28;46637 B17088.46;46949 B17088.48;47415 B17088.30;47499 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1076533) 33554432, degreeTerms% "14844 1;14\
    849 -1;26371 -1;30056 -1;33501 -1;36316 -1;30141 -1;36329 -1;41400 -1;42548 -1;37390 -1;41\
    309 -1;41949 -1;42614 -1;41726 -1;45850 -1;46443 -1;46721 -1;33635 -1;41323 -1;45229 -1;45\
    865 -1;36509 -1;42654 -1;45947 -1;46751 -1;42188 -1;46479 -1;46617 -1;46912 -1;43186 -1;46\
    949 -1;47427 -1;47499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14849 B17088.0;26371 B17088.63;30056 B17088.62;33501 B17088.3;36316 B17088.4;30141 B17088.35;3\
    6329 B17088.36;41400 B17088.64;42548 B17088.8;37390 B17088.51;41309 B17088.52;41949 B17088.65;\
    42614 B17088.12;41726 B17088.39;45850 B17088.40;46443 B17088.66;46721 B17088.16;33635 B17088.5\
    9;41323 B17088.60;45229 B17088.19;45865 B17088.20;36509 B17088.43;42654 B17088.44;45947 B17088\
    .23;46751 B17088.24;42188 B17088.55;46479 B17088.56;46617 B17088.67;46912 B17088.28;43186 B170\
    88.47;46949 B17088.48;47427 B17088.68;47499 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-875107) 67108864, degreeTerms% "14844 1;14848 -\
    1;27078 -1;30104 -1;33501 -1;36316 -1;38935 -1;41378 -1;41400 -1;42548 -1;34046 -1;36476 -1;41\
    949 -1;42614 -1;45429 -1;45920 -1;46443 -1;46721 -1;39193 -1;41642 -1;45229 -1;45865 -1;45433 \
    -1;46417 -1;45947 -1;46751 -1;42462 -1;43141 -1;46617 -1;46912 -1;47356 -1;47415 -1;47427 -1;4\
    7499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14848 B17088.0;27078 B17088.1;30104 B17088.2;33501 B17088.3;36316 B17088.4;38935 B17088.5;4137\
    8 B17088.6;41400 B17088.64;42548 B17088.8;34046 B17088.9;36476 B17088.10;41949 B17088.65;4261\
    4 B17088.12;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;39193 B17088.17;41\
    642 B17088.18;45229 B17088.19;45865 B17088.20;45433 B17088.21;46417 B17088.22;45947 B17088.23;\
    46751 B17088.24;42462 B17088.25;43141 B17088.26;46617 B17088.67;46912 B17088.28;47356 B17088.6\
    9;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1624679) 67108864, degreeTerms% "14844 1;14\
    847 -1;27114 -1;33472 -1;30141 -1;36329 -1;38935 -1;41378 -1;41400 -1;42548 -1;39265 -1;45\
    216 -1;41726 -1;45850 -1;45429 -1;45920 -1;46443 -1;46721 -1;34077 -1;41955 -1;36509 -1;42\
    654 -1;45433 -1;46417 -1;45947 -1;46751 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47\
    415 -1;47427 -1;47499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14847 B17088.0;27114 B17088.33;33472 B17088.34;30141 B17088.35;36329 B17088.36;38935 B17088.5;\
    41378 B17088.6;41400 B17088.64;42548 B17088.8;39265 B17088.37;45216 B17088.38;41726 B17088.39;\
    45850 B17088.40;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;34077 B17088.4\
    1;41955 B17088.42;36509 B17088.43;42654 B17088.44;45433 B17088.21;46417 B17088.22;45947 B17088\
    .23;46751 B17088.24;42468 B17088.45;46637 B17088.46;43186 B17088.47;46949 B17088.48;47356 B170\
    88.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-702889) 33554432, degreeTerms% "14844 1;14846 -\
    1;30567 -1;33614 -1;37390 -1;41309 -1;34046 -1;36476 -1;41949 -1;42614 -1;39265 -1;45216 -1;41\
    726 -1;45850 -1;45429 -1;45920 -1;46443 -1;46721 -1;37615 -1;42152 -1;42188 -1;46479 -1;42462 \
    -1;43141 -1;46617 -1;46912 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47415 -1;47427 -1;4\
    7499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14846 B17088.0;30567 B17088.49;33614 B17088.50;37390 B17088.51;41309 B17088.52;34046 B17088.9;\
    36476 B17088.10;41949 B17088.65;42614 B17088.12;39265 B17088.37;45216 B17088.38;41726 B17088.3\
    9;45850 B17088.40;45429 B17088.13;45920 B17088.14;46443 B17088.66;46721 B17088.16;37615 B17088\
    .53;42152 B17088.54;42188 B17088.55;46479 B17088.56;42462 B17088.25;43141 B17088.26;46617 B170\
    88.67;46912 B17088.28;42468 B17088.45;46637 B17088.46;43186 B17088.47;46949 B17088.48;47356 B1\
    7088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14844 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-566133) 33554432, degreeTerms% "14844 1;14845 -\
    1;30531 -1;37322 -1;33635 -1;41323 -1;39193 -1;41642 -1;45229 -1;45865 -1;34077 -1;41955 -1;36\
    509 -1;42654 -1;45433 -1;46417 -1;45947 -1;46751 -1;37615 -1;42152 -1;42188 -1;46479 -1;42462 \
    -1;43141 -1;46617 -1;46912 -1;42468 -1;46637 -1;43186 -1;46949 -1;47356 -1;47415 -1;47427 -1;4\
    7499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14845 B17088.0;30531 B17088.57;37322 B17088.58;33635 B17088.59;41323 B17088.60;39193 B170\
      88.17;41642 B17088.18;45229 B17088.19;45865 B17088.20;34077 B17088.41;41955 B17088.42;36\
      509 B17088.43;42654 B17088.44;45433 B17088.21;46417 B17088.22;45947 B17088.23;46751 B170\
      88.24;37615 B17088.53;42152 B17088.54;42188 B17088.55;46479 B17088.56;42462 B17088.25;43\
      141 B17088.26;46617 B17088.67;46912 B17088.28;42468 B17088.45;46637 B17088.46;43186 B170\
      88.47;46949 B17088.48;47356 B17088.69;47415 B17088.30;47427 B17088.68;47499 B17088.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-396759) 33554432, degreeTerms% "14851 1;14\
    857 -1;26353 -1;30057 -1;30108 -1;36318 -1;33467 -1;36328 -1;41380 -1;42550 -1;33611 -1;41\
    306 -1;36479 -1;42619 -1;45209 -1;45851 -1;45923 -1;46724 -1;37327 -1;41326 -1;41649 -1;45\
    864 -1;41941 -1;42645 -1;46413 -1;46748 -1;42150 -1;46477 -1;43145 -1;46915 -1;46613 -1;46\
    938 -1;47418 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14857 B17088.0;26353 B17088.61;30057 B17088.62;30108 B17088.2;36318 B17088.4;33467 B17088\
      .34;36328 B17088.36;41380 B17088.6;42550 B17088.8;33611 B17088.50;41306 B17088.52;36479 \
      B17088.10;42619 B17088.12;45209 B17088.38;45851 B17088.40;45923 B17088.14;46724 B17088.1\
      6;37327 B17088.58;41326 B17088.60;41649 B17088.18;45864 B17088.20;41941 B17088.42;42645 \
      B17088.44;46413 B17088.22;46748 B17088.24;42150 B17088.54;46477 B17088.56;43145 B17088.2\
      6;46915 B17088.28;46613 B17088.46;46938 B17088.48;47418 B17088.30;47500 B17088.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1190945) 33554432, degreeTerms% "14851 1;1\
    4856 -1;26370 -1;30057 -1;33516 -1;36318 -1;30132 -1;36328 -1;41396 -1;42550 -1;37376 -1;4\
    1306 -1;41972 -1;42619 -1;41698 -1;45851 -1;46445 -1;46724 -1;33638 -1;41326 -1;45251 -1;4\
    5864 -1;36499 -1;42645 -1;45941 -1;46748 -1;42190 -1;46477 -1;46647 -1;46915 -1;43169 -1;4\
    6938 -1;47426 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14856 B17088.0;26370 B17088.63;30057 B17088.62;33516 B17088.3;36318 B17088.4;30132 B17088\
      .35;36328 B17088.36;41396 B17088.7;42550 B17088.8;37376 B17088.51;41306 B17088.52;41972 \
      B17088.65;42619 B17088.12;41698 B17088.39;45851 B17088.40;46445 B17088.66;46724 B17088.1\
      6;33638 B17088.59;41326 B17088.60;45251 B17088.19;45864 B17088.20;36499 B17088.43;42645 \
      B17088.44;45941 B17088.23;46748 B17088.24;42190 B17088.55;46477 B17088.56;46647 B17088.2\
      7;46915 B17088.28;43169 B17088.47;46938 B17088.48;47426 B17088.68;47500 B17088.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-198827) 67108864, degreeTerms% "14851 1;14\
    855 -1;27111 -1;30108 -1;33516 -1;36318 -1;38936 -1;41380 -1;41396 -1;42550 -1;34086 -1;36\
    479 -1;41972 -1;42619 -1;45438 -1;45923 -1;46445 -1;46724 -1;39238 -1;41649 -1;45251 -1;45\
    864 -1;45424 -1;46413 -1;45941 -1;46748 -1;42482 -1;43145 -1;46647 -1;46915 -1;47359 -1;47\
    418 -1;47426 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14855 B17088.0;27111 B17088.1;30108 B17088.2;33516 B17088.3;36318 B17088.4;38936 B17088.70;413\
    80 B17088.6;41396 B17088.7;42550 B17088.8;34086 B17088.9;36479 B17088.10;41972 B17088.65;4261\
    9 B17088.12;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088.16;39238 B17088.17;41\
    649 B17088.18;45251 B17088.19;45864 B17088.20;45424 B17088.21;46413 B17088.22;45941 B17088.23;\
    46748 B17088.24;42482 B17088.71;43145 B17088.26;46647 B17088.27;46915 B17088.28;47359 B17088.7\
    2;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2436977) 67108864, degreeTerms% "14851 1;1\
    4854 -1;27079 -1;33467 -1;30132 -1;36328 -1;38936 -1;41380 -1;41396 -1;42550 -1;39199 -1;4\
    5209 -1;41698 -1;45851 -1;45438 -1;45923 -1;46445 -1;46724 -1;34042 -1;41941 -1;36499 -1;4\
    2645 -1;45424 -1;46413 -1;45941 -1;46748 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;4\
    7418 -1;47426 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14854 B17088.0;27079 B17088.33;33467 B17088.34;30132 B17088.35;36328 B17088.36;38936 B170\
      88.70;41380 B17088.6;41396 B17088.7;42550 B17088.8;39199 B17088.37;45209 B17088.38;4169\
      8 B17088.39;45851 B17088.40;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088\
      .16;34042 B17088.41;41941 B17088.42;36499 B17088.43;42645 B17088.44;45424 B17088.21;4641\
      3 B17088.22;45941 B17088.23;46748 B17088.24;42459 B17088.73;46613 B17088.46;43169 B17088\
      .47;46938 B17088.48;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-182043) 16777216, degreeTerms% "14851 1;14\
    853 -1;30543 -1;33611 -1;37376 -1;41306 -1;34086 -1;36479 -1;41972 -1;42619 -1;39199 -1;45\
    209 -1;41698 -1;45851 -1;45438 -1;45923 -1;46445 -1;46724 -1;37618 -1;42150 -1;42190 -1;46\
    477 -1;42482 -1;43145 -1;46647 -1;46915 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;47\
    418 -1;47426 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14853 B17088.0;30543 B17088.49;33611 B17088.50;37376 B17088.51;41306 B17088.52;34086 B17088.9;\
    36479 B17088.10;41972 B17088.65;42619 B17088.12;39199 B17088.37;45209 B17088.38;41698 B17088.3\
    9;45851 B17088.40;45438 B17088.13;45923 B17088.14;46445 B17088.66;46724 B17088.16;37618 B17088\
    .53;42150 B17088.54;42190 B17088.55;46477 B17088.56;42482 B17088.71;43145 B17088.26;46647 B170\
    88.27;46915 B17088.28;42459 B17088.73;46613 B17088.46;43169 B17088.47;46938 B17088.48;47359 B1\
    7088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14851 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1583979) 33554432, degreeTerms% "14851 1;1\
    4852 -1;30537 -1;37327 -1;33638 -1;41326 -1;39238 -1;41649 -1;45251 -1;45864 -1;34042 -1;4\
    1941 -1;36499 -1;42645 -1;45424 -1;46413 -1;45941 -1;46748 -1;37618 -1;42150 -1;42190 -1;4\
    6477 -1;42482 -1;43145 -1;46647 -1;46915 -1;42459 -1;46613 -1;43169 -1;46938 -1;47359 -1;4\
    7418 -1;47426 -1;47500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14852 B17088.0;30537 B17088.57;37327 B17088.58;33638 B17088.59;41326 B17088.60;39238 B170\
      88.17;41649 B17088.18;45251 B17088.19;45864 B17088.20;34042 B17088.41;41941 B17088.42;36\
      499 B17088.43;42645 B17088.44;45424 B17088.21;46413 B17088.22;45941 B17088.23;46748 B170\
      88.24;37618 B17088.53;42150 B17088.54;42190 B17088.55;46477 B17088.56;42482 B17088.71;43\
      145 B17088.26;46647 B17088.27;46915 B17088.28;42459 B17088.73;46613 B17088.46;43169 B170\
      88.47;46938 B17088.48;47359 B17088.72;47418 B17088.30;47426 B17088.68;47500 B17088.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1758471) 67108864, degreeTerms% "14858 1;14861 \
    -1;26376 -1;30063 -1;30124 -1;36336 -2;33490 -1;41384 -1;42551 -1;33659 -1;41352 -2;36502 -1;4\
    2637 -2;45234 -1;45873 -2;45932 -1;46765 -2;37391 -1;41707 -1;41932 -1;46426 -1;42222 -1;4650\
    7 -1;43180 -1;46942 -2;46622 -1;47423 -1;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14861 B17088.74;26376 B17088.61;30063 B17088.62;30124 B17088.2;36336 B17088.4;33490 B17088.34;\
    36336 B17088.36;41384 B17088.6;42551 B17088.8;33659 B17088.50;41352 B17088.52;36502 B17088.10;\
    42637 B17088.12;45234 B17088.38;45873 B17088.40;45932 B17088.14;46765 B17088.16;37391 B17088.5\
    8;41352 B17088.60;41707 B17088.18;45873 B17088.20;41932 B17088.75;42637 B17088.44;46426 B17088\
    .22;46765 B17088.24;42222 B17088.54;46507 B17088.56;43180 B17088.26;46942 B17088.28;46622 B170\
    88.76;46942 B17088.48;47423 B17088.30;47501 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1758471) 67108864, degreeTerms% "14858 1;14861 \
    -1;26376 -1;30063 -1;33490 -1;36336 -2;30124 -1;41384 -1;42551 -1;37391 -1;41352 -2;41932 -1;4\
    2637 -2;41707 -1;45873 -2;46426 -1;46765 -2;33659 -1;45234 -1;36502 -1;45932 -1;42222 -1;4650\
    7 -1;46622 -1;46942 -2;43180 -1;47423 -1;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14861 B17088.74;26376 B17088.61;30063 B17088.62;30124 B17088.2;36336 B17088.4;33490 B17088.34;\
    36336 B17088.36;41384 B17088.6;42551 B17088.8;33659 B17088.50;41352 B17088.52;36502 B17088.10;\
    42637 B17088.12;45234 B17088.38;45873 B17088.40;45932 B17088.14;46765 B17088.16;37391 B17088.5\
    8;41352 B17088.60;41707 B17088.18;45873 B17088.20;41932 B17088.75;42637 B17088.44;46426 B17088\
    .22;46765 B17088.24;42222 B17088.54;46507 B17088.56;43180 B17088.26;46942 B17088.28;46622 B170\
    88.76;46942 B17088.48;47423 B17088.30;47501 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-639699) 33554432, degreeTerms% "14858 1;14860 -\
    1;27063 -1;30124 -1;33490 -1;36336 -1;38911 -1;41384 -2;42551 -1;34049 -1;36502 -1;41932 -1;42\
    637 -1;45407 -2;45932 -2;46426 -2;46765 -2;39212 -1;41707 -1;45234 -1;45873 -1;42487 -1;43180 \
    -1;46622 -1;46942 -1;47362 -1;47423 -2;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14860 B17088.74;27063 B17088.1;30124 B17088.2;33490 B17088.3;36336 B17088.4;38911 B17088.5;413\
    84 B17088.6;41384 B17088.7;42551 B17088.8;34049 B17088.9;36502 B17088.10;41932 B17088.11;4263\
    7 B17088.12;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;39212 B17088.17;41\
    707 B17088.18;45234 B17088.19;45873 B17088.20;45407 B17088.21;46426 B17088.22;45932 B17088.23;\
    46765 B17088.24;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;47362 B17088.7\
    7;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-639699) 33554432, degreeTerms% "14858 1;14860 -\
    1;27063 -1;33490 -1;30124 -1;36336 -1;38911 -1;41384 -2;42551 -1;39212 -1;45234 -1;41707 -1;45\
    873 -1;45407 -2;45932 -2;46426 -2;46765 -2;34049 -1;41932 -1;36502 -1;42637 -1;42487 -1;46622 \
    -1;43180 -1;46942 -1;47362 -1;47423 -2;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14860 B17088.74;27063 B17088.1;30124 B17088.2;33490 B17088.3;36336 B17088.4;38911 B17088.5;413\
    84 B17088.6;41384 B17088.7;42551 B17088.8;34049 B17088.9;36502 B17088.10;41932 B17088.11;4263\
    7 B17088.12;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B17088.16;39212 B17088.17;41\
    707 B17088.18;45234 B17088.19;45873 B17088.20;45407 B17088.21;46426 B17088.22;45932 B17088.23;\
    46765 B17088.24;42487 B17088.25;43180 B17088.26;46622 B17088.27;46942 B17088.28;47362 B17088.7\
    7;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1509703) 67108864, degreeTerms% "14858 1;14859 \
    -1;30582 -1;33659 -1;37391 -1;41352 -1;34049 -1;36502 -1;41932 -1;42637 -1;39212 -1;45234 -1;4\
    1707 -1;45873 -1;45407 -1;45932 -1;46426 -1;46765 -1;37644 -1;42222 -2;46507 -1;42487 -2;4318\
    0 -2;46622 -2;46942 -2;47362 -1;47423 -2;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14859 B17088.74;30582 B17088.49;33659 B17088.50;37391 B17088.51;41352 B17088.52;34049 B17\
      088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;39212 B17088.37;45234 B17088.38;41\
      707 B17088.39;45873 B17088.40;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B170\
      88.16;37644 B17088.78;42222 B17088.54;42222 B17088.55;46507 B17088.56;42487 B17088.25;43\
      180 B17088.26;46622 B17088.27;46942 B17088.28;42487 B17088.73;46622 B17088.76;43180 B170\
      88.47;46942 B17088.48;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14858 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1509703) 67108864, degreeTerms% "14858 1;14859 \
    -1;30582 -1;37391 -1;33659 -1;41352 -1;39212 -1;41707 -1;45234 -1;45873 -1;34049 -1;41932 -1;3\
    6502 -1;42637 -1;45407 -1;46426 -1;45932 -1;46765 -1;37644 -1;42222 -2;46507 -1;42487 -2;4318\
    0 -2;46622 -2;46942 -2;47362 -1;47423 -2;47501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14859 B17088.74;30582 B17088.49;33659 B17088.50;37391 B17088.51;41352 B17088.52;34049 B17\
      088.9;36502 B17088.10;41932 B17088.11;42637 B17088.12;39212 B17088.37;45234 B17088.38;41\
      707 B17088.39;45873 B17088.40;45407 B17088.13;45932 B17088.14;46426 B17088.15;46765 B170\
      88.16;37644 B17088.78;42222 B17088.54;42222 B17088.55;46507 B17088.56;42487 B17088.25;43\
      180 B17088.26;46622 B17088.27;46942 B17088.28;42487 B17088.73;46622 B17088.76;43180 B170\
      88.47;46942 B17088.48;47362 B17088.77;47423 B17088.30;47423 B17088.31;47501 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-120357) 4194304, degreeTerms% "14862 1;1486\
    8 -1;26377 -1;30064 -1;30125 -1;36337 -1;33496 -1;36338 -1;41386 -1;42553 -1;33657 -1;4135\
    3 -1;36498 -1;42638 -1;45240 -1;45874 -1;45934 -1;46766 -1;37377 -1;41347 -1;41694 -1;4587\
    5 -1;41937 -1;42643 -1;46432 -1;46769 -1;42212 -1;46506 -1;43168 -1;46937 -1;46626 -1;4694\
    4 -1;47424 -1;47502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14868 B17088.0;26377 B17088.61;30064 B17088.62;30125 B17088.2;36337 B17088.4;33496 B17088\
      .34;36338 B17088.36;41386 B17088.6;42553 B17088.8;33657 B17088.50;41353 B17088.52;36498 \
      B17088.10;42638 B17088.12;45240 B17088.38;45874 B17088.40;45934 B17088.14;46766 B17088.1\
      6;37377 B17088.58;41347 B17088.60;41694 B17088.18;45875 B17088.20;41937 B17088.42;42643 \
      B17088.44;46432 B17088.22;46769 B17088.24;42212 B17088.54;46506 B17088.79;43168 B17088.2\
      6;46937 B17088.28;46626 B17088.46;46944 B17088.48;47424 B17088.30;47502 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-380341) 33554432, degreeTerms% "14862 1;14867 -\
    1;26378 -1;30064 -1;33491 -1;36337 -1;30129 -1;36338 -1;41388 -1;42553 -1;37392 -1;41353 -1;41\
    933 -1;42638 -1;41712 -1;45874 -1;46428 -1;46766 -1;33645 -1;41347 -1;45227 -1;45875 -1;36505 \
    -1;42643 -1;45937 -1;46769 -1;42201 -1;46506 -1;46611 -1;46937 -1;43182 -1;46944 -1;47427 -1;4\
    7502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14867 B17088.0;26378 B17088.63;30064 B17088.62;33491 B17088.3;36337 B17088.4;30129 B17088\
      .35;36338 B17088.36;41388 B17088.7;42553 B17088.8;37392 B17088.51;41353 B17088.52;41933 \
      B17088.65;42638 B17088.12;41712 B17088.39;45874 B17088.40;46428 B17088.15;46766 B17088.1\
      6;33645 B17088.59;41347 B17088.60;45227 B17088.19;45875 B17088.20;36505 B17088.43;42643 \
      B17088.44;45937 B17088.23;46769 B17088.24;42201 B17088.55;46506 B17088.79;46611 B17088.6\
      7;46937 B17088.28;43182 B17088.47;46944 B17088.48;47427 B17088.31;47502 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1629439) 67108864, degreeTerms% "14862 1;14\
    866 -1;27064 -1;30125 -1;33491 -1;36337 -1;38913 -1;41386 -1;41388 -1;42553 -1;34039 -1;36\
    498 -1;41933 -1;42638 -1;45409 -1;45934 -1;46428 -1;46766 -1;39191 -1;41694 -1;45227 -1;45\
    875 -1;45411 -1;46432 -1;45937 -1;46769 -1;42457 -1;43168 -1;46611 -1;46937 -1;47356 -1;47\
    424 -1;47427 -1;47502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14866 B17088.0;27064 B17088.1;30125 B17088.2;33491 B17088.3;36337 B17088.4;38913 B17088.5;4138\
    6 B17088.6;41388 B17088.7;42553 B17088.8;34039 B17088.9;36498 B17088.10;41933 B17088.65;42638 \
    B17088.12;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.16;39191 B17088.17;4169\
    4 B17088.18;45227 B17088.19;45875 B17088.20;45411 B17088.21;46432 B17088.22;45937 B17088.23;46\
    769 B17088.24;42457 B17088.25;43168 B17088.26;46611 B17088.67;46937 B17088.28;47356 B17088.77;\
    47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-474939) 16777216, degreeTerms% "14862 1;14865 -\
    1;27072 -1;33496 -1;30129 -1;36338 -1;38913 -1;41386 -1;41388 -1;42553 -1;39221 -1;45240 -1;41\
    712 -1;45874 -1;45409 -1;45934 -1;46428 -1;46766 -1;34053 -1;41937 -1;36505 -1;42643 -1;45411 \
    -1;46432 -1;45937 -1;46769 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;47424 -1;47427 -1;4\
    7502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14865 B17088.0;27072 B17088.33;33496 B17088.34;30129 B17088.35;36338 B17088.36;38913 B170\
      88.5;41386 B17088.6;41388 B17088.7;42553 B17088.8;39221 B17088.37;45240 B17088.38;41712 \
      B17088.39;45874 B17088.40;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.1\
      6;34053 B17088.41;41937 B17088.42;36505 B17088.43;42643 B17088.44;45411 B17088.21;46432 \
      B17088.22;45937 B17088.23;46769 B17088.24;42480 B17088.45;46626 B17088.46;43182 B17088.4\
      7;46944 B17088.48;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2349161) 67108864, degreeTerms% "14862 1;1\
    4864 -1;30580 -1;33657 -1;37392 -1;41353 -1;34039 -1;36498 -1;41933 -1;42638 -1;39221 -1;4\
    5240 -1;41712 -1;45874 -1;45409 -1;45934 -1;46428 -1;46766 -1;37631 -1;42212 -1;42201 -1;4\
    6506 -1;42457 -1;43168 -1;46611 -1;46937 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;4\
    7424 -1;47427 -1;47502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14864 B17088.0;30580 B17088.49;33657 B17088.50;37392 B17088.51;41353 B17088.52;34039 B17088.9;\
    36498 B17088.10;41933 B17088.65;42638 B17088.12;39221 B17088.37;45240 B17088.38;41712 B17088.3\
    9;45874 B17088.40;45409 B17088.13;45934 B17088.14;46428 B17088.15;46766 B17088.16;37631 B17088\
    .53;42212 B17088.54;42201 B17088.55;46506 B17088.79;42457 B17088.25;43168 B17088.26;46611 B170\
    88.67;46937 B17088.28;42480 B17088.45;46626 B17088.46;43182 B17088.47;46944 B17088.48;47356 B1\
    7088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14862 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-438827) 16777216, degreeTerms% "14862 1;14\
    863 -1;30547 -1;37377 -1;33645 -1;41347 -1;39191 -1;41694 -1;45227 -1;45875 -1;34053 -1;41\
    937 -1;36505 -1;42643 -1;45411 -1;46432 -1;45937 -1;46769 -1;37631 -1;42212 -1;42201 -1;46\
    506 -1;42457 -1;43168 -1;46611 -1;46937 -1;42480 -1;46626 -1;43182 -1;46944 -1;47356 -1;47\
    424 -1;47427 -1;47502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14863 B17088.0;30547 B17088.57;37377 B17088.58;33645 B17088.59;41347 B17088.60;39191 B170\
      88.17;41694 B17088.18;45227 B17088.19;45875 B17088.20;34053 B17088.41;41937 B17088.42;36\
      505 B17088.43;42643 B17088.44;45411 B17088.21;46432 B17088.22;45937 B17088.23;46769 B170\
      88.24;37631 B17088.53;42212 B17088.54;42201 B17088.55;46506 B17088.79;42457 B17088.25;43\
      168 B17088.26;46611 B17088.67;46937 B17088.28;42480 B17088.45;46626 B17088.46;43182 B170\
      88.47;46944 B17088.48;47356 B17088.77;47424 B17088.30;47427 B17088.31;47502 B17088.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (36695) 16777216, degreeTerms% "14869 1;1487\
    5 -1;26379 -1;30065 -1;30130 -1;36339 -1;33517 -1;36342 -1;41392 -1;42558 -1;33656 -1;4135\
    4 -1;36497 -1;42644 -1;45261 -1;45877 -1;45940 -1;46770 -1;37373 -1;41345 -1;41692 -1;4588\
    0 -1;41969 -1;42664 -1;46447 -1;46779 -1;42208 -1;46504 -1;43166 -1;46936 -1;46651 -1;4695\
    3 -1;47428 -1;47503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14875 B17088.0;26379 B17088.61;30065 B17088.62;30130 B17088.2;36339 B17088.4;33517 B17088\
      .34;36342 B17088.36;41392 B17088.6;42558 B17088.8;33656 B17088.50;41354 B17088.52;36497 \
      B17088.10;42644 B17088.12;45261 B17088.38;45877 B17088.40;45940 B17088.14;46770 B17088.1\
      6;37373 B17088.58;41345 B17088.60;41692 B17088.18;45880 B17088.20;41969 B17088.42;42664 \
      B17088.44;46447 B17088.22;46779 B17088.24;42208 B17088.54;46504 B17088.79;43166 B17088.2\
      6;46936 B17088.28;46651 B17088.46;46953 B17088.48;47428 B17088.30;47503 B17088.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1193507) 67108864, degreeTerms% "14869 1;14\
    874 -1;26381 -1;30065 -1;33497 -1;36339 -1;30144 -1;36342 -1;41398 -1;42558 -1;37393 -1;41\
    354 -1;41939 -1;42644 -1;41727 -1;45877 -1;46442 -1;46770 -1;33641 -1;41345 -1;45226 -1;45\
    880 -1;36511 -1;42664 -1;45952 -1;46779 -1;42195 -1;46504 -1;46609 -1;46936 -1;43189 -1;46\
    953 -1;47431 -1;47503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14874 B17088.0;26381 B17088.63;30065 B17088.62;33497 B17088.3;36339 B17088.4;30144 B17088\
      .35;36342 B17088.36;41398 B17088.7;42558 B17088.8;37393 B17088.51;41354 B17088.52;41939 \
      B17088.65;42644 B17088.12;41727 B17088.39;45877 B17088.40;46442 B17088.15;46770 B17088.1\
      6;33641 B17088.59;41345 B17088.60;45226 B17088.19;45880 B17088.20;36511 B17088.43;42664 \
      B17088.44;45952 B17088.23;46779 B17088.24;42195 B17088.55;46504 B17088.79;46609 B17088.6\
      7;46936 B17088.28;43189 B17088.47;46953 B17088.48;47431 B17088.31;47503 B17088.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (295375) 67108864, degreeTerms% "14869 1;14873 -\
    1;27073 -1;30130 -1;33497 -1;36339 -1;38929 -1;41392 -1;41398 -1;42558 -1;34038 -1;36497 -1;41\
    939 -1;42644 -1;45420 -1;45940 -1;46442 -1;46770 -1;39189 -1;41692 -1;45226 -1;45880 -1;45431 \
    -1;46447 -1;45952 -1;46779 -1;42454 -1;43166 -1;46609 -1;46936 -1;47354 -1;47428 -1;47431 -1;4\
    7503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14873 B17088.0;27073 B17088.1;30130 B17088.2;33497 B17088.3;36339 B17088.4;38929 B17088.5;4139\
    2 B17088.6;41398 B17088.7;42558 B17088.8;34038 B17088.9;36497 B17088.10;41939 B17088.65;42644 \
    B17088.12;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.16;39189 B17088.17;4169\
    2 B17088.18;45226 B17088.19;45880 B17088.20;45431 B17088.21;46447 B17088.22;45952 B17088.23;46\
    779 B17088.24;42454 B17088.25;43166 B17088.26;46609 B17088.67;46936 B17088.28;47354 B17088.69;\
    47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (40103) 4194304, degreeTerms% "14869 1;1487\
    2 -1;27117 -1;33517 -1;30144 -1;36342 -1;38929 -1;41392 -1;41398 -1;42558 -1;39266 -1;4526\
    1 -1;41727 -1;45877 -1;45420 -1;45940 -1;46442 -1;46770 -1;34083 -1;41969 -1;36511 -1;4266\
    4 -1;45431 -1;46447 -1;45952 -1;46779 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;4742\
    8 -1;47431 -1;47503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14872 B17088.0;27117 B17088.33;33517 B17088.34;30144 B17088.35;36342 B17088.36;38929 B170\
      88.5;41392 B17088.6;41398 B17088.7;42558 B17088.8;39266 B17088.37;45261 B17088.38;41727 \
      B17088.39;45877 B17088.40;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.1\
      6;34083 B17088.41;41969 B17088.42;36511 B17088.43;42664 B17088.44;45431 B17088.21;46447 \
      B17088.22;45952 B17088.23;46779 B17088.24;42478 B17088.45;46651 B17088.46;43189 B17088.4\
      7;46953 B17088.48;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4585) 8388608, degreeTerms% "14869 1;14871 \
    -1;30579 -1;33656 -1;37393 -1;41354 -1;34038 -1;36497 -1;41939 -1;42644 -1;39266 -1;45261 \
    -1;41727 -1;45877 -1;45420 -1;45940 -1;46442 -1;46770 -1;37624 -1;42208 -1;42195 -1;46504 \
    -1;42454 -1;43166 -1;46609 -1;46936 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;47428 \
    -1;47431 -1;47503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14871 B17088.0;30579 B17088.49;33656 B17088.50;37393 B17088.51;41354 B17088.52;34038 B17088.9;\
    36497 B17088.10;41939 B17088.65;42644 B17088.12;39266 B17088.37;45261 B17088.38;41727 B17088.3\
    9;45877 B17088.40;45420 B17088.13;45940 B17088.14;46442 B17088.15;46770 B17088.16;37624 B17088\
    .53;42208 B17088.54;42195 B17088.55;46504 B17088.79;42454 B17088.25;43166 B17088.26;46609 B170\
    88.67;46936 B17088.28;42478 B17088.45;46651 B17088.46;43189 B17088.47;46953 B17088.48;47354 B1\
    7088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14869 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-147975) 16777216, degreeTerms% "14869 1;14870 -\
    1;30540 -1;37373 -1;33641 -1;41345 -1;39189 -1;41692 -1;45226 -1;45880 -1;34083 -1;41969 -1;36\
    511 -1;42664 -1;45431 -1;46447 -1;45952 -1;46779 -1;37624 -1;42208 -1;42195 -1;46504 -1;42454 \
    -1;43166 -1;46609 -1;46936 -1;42478 -1;46651 -1;43189 -1;46953 -1;47354 -1;47428 -1;47431 -1;4\
    7503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14870 B17088.0;30540 B17088.57;37373 B17088.58;33641 B17088.59;41345 B17088.60;39189 B170\
      88.17;41692 B17088.18;45226 B17088.19;45880 B17088.20;34083 B17088.41;41969 B17088.42;36\
      511 B17088.43;42664 B17088.44;45431 B17088.21;46447 B17088.22;45952 B17088.23;46779 B170\
      88.24;37624 B17088.53;42208 B17088.54;42195 B17088.55;46504 B17088.79;42454 B17088.25;43\
      166 B17088.26;46609 B17088.67;46936 B17088.28;42478 B17088.45;46651 B17088.46;43189 B170\
      88.47;46953 B17088.48;47354 B17088.69;47428 B17088.30;47431 B17088.31;47503 B17088.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-873691) 67108864, degreeTerms% "14876 1;14879 -\
    1;26380 -1;30066 -1;30134 -1;36341 -2;33502 -1;41394 -1;42559 -1;33644 -1;41348 -2;36500 -1;42\
    649 -2;45233 -1;45878 -2;45943 -1;46773 -2;37378 -1;41699 -1;41946 -1;46444 -1;42197 -1;46505 \
    -1;43170 -1;46939 -2;46615 -1;47430 -1;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14879 B17088.74;26380 B17088.61;30066 B17088.62;30134 B17088.2;36341 B17088.4;33502 B17088.34;\
    36341 B17088.36;41394 B17088.6;42559 B17088.8;33644 B17088.50;41348 B17088.52;36500 B17088.10;\
    42649 B17088.12;45233 B17088.38;45878 B17088.40;45943 B17088.14;46773 B17088.16;37378 B17088.5\
    8;41348 B17088.60;41699 B17088.18;45878 B17088.20;41946 B17088.42;42649 B17088.44;46444 B17088\
    .22;46773 B17088.24;42197 B17088.54;46505 B17088.56;43170 B17088.26;46939 B17088.28;46615 B170\
    88.46;46939 B17088.48;47430 B17088.30;47504 B17088.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-873691) 67108864, degreeTerms% "14876 1;14879 -\
    1;26380 -1;30066 -1;33502 -1;36341 -2;30134 -1;41394 -1;42559 -1;37378 -1;41348 -2;41946 -1;42\
    649 -2;41699 -1;45878 -2;46444 -1;46773 -2;33644 -1;45233 -1;36500 -1;45943 -1;42197 -1;46505 \
    -1;46615 -1;46939 -2;43170 -1;47430 -1;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14879 B17088.74;26380 B17088.61;30066 B17088.62;30134 B17088.2;36341 B17088.4;33502 B17088.34;\
    36341 B17088.36;41394 B17088.6;42559 B17088.8;33644 B17088.50;41348 B17088.52;36500 B17088.10;\
    42649 B17088.12;45233 B17088.38;45878 B17088.40;45943 B17088.14;46773 B17088.16;37378 B17088.5\
    8;41348 B17088.60;41699 B17088.18;45878 B17088.20;41946 B17088.42;42649 B17088.44;46444 B17088\
    .22;46773 B17088.24;42197 B17088.54;46505 B17088.56;43170 B17088.26;46939 B17088.28;46615 B170\
    88.46;46939 B17088.48;47430 B17088.30;47504 B17088.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-465045) 33554432, degreeTerms% "14876 1;14878 -\
    1;27081 -1;30134 -1;33502 -1;36341 -1;38931 -1;41394 -2;42559 -1;34043 -1;36500 -1;41946 -1;42\
    649 -1;45422 -2;45943 -2;46444 -2;46773 -2;39200 -1;41699 -1;45233 -1;45878 -1;42461 -1;43170 \
    -1;46615 -1;46939 -1;47358 -1;47430 -2;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14878 B17088.74;27081 B17088.1;30134 B17088.2;33502 B17088.3;36341 B17088.4;38931 B17088.5;413\
    94 B17088.6;41394 B17088.7;42559 B17088.8;34043 B17088.9;36500 B17088.10;41946 B17088.65;4264\
    9 B17088.12;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;39200 B17088.17;41\
    699 B17088.18;45233 B17088.19;45878 B17088.20;45422 B17088.21;46444 B17088.22;45943 B17088.23;\
    46773 B17088.24;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;47358 B17088.7\
    2;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-465045) 33554432, degreeTerms% "14876 1;14878 -\
    1;27081 -1;33502 -1;30134 -1;36341 -1;38931 -1;41394 -2;42559 -1;39200 -1;45233 -1;41699 -1;45\
    878 -1;45422 -2;45943 -2;46444 -2;46773 -2;34043 -1;41946 -1;36500 -1;42649 -1;42461 -1;46615 \
    -1;43170 -1;46939 -1;47358 -1;47430 -2;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14878 B17088.74;27081 B17088.1;30134 B17088.2;33502 B17088.3;36341 B17088.4;38931 B17088.5;413\
    94 B17088.6;41394 B17088.7;42559 B17088.8;34043 B17088.9;36500 B17088.10;41946 B17088.65;4264\
    9 B17088.12;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B17088.16;39200 B17088.17;41\
    699 B17088.18;45233 B17088.19;45878 B17088.20;45422 B17088.21;46444 B17088.22;45943 B17088.23;\
    46773 B17088.24;42461 B17088.25;43170 B17088.26;46615 B17088.67;46939 B17088.28;47358 B17088.7\
    2;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1153761) 67108864, degreeTerms% "14876 1;14877 \
    -1;30546 -1;33644 -1;37378 -1;41348 -1;34043 -1;36500 -1;41946 -1;42649 -1;39200 -1;45233 -1;4\
    1699 -1;45878 -1;45422 -1;45943 -1;46444 -1;46773 -1;37626 -1;42197 -2;46505 -1;42461 -2;4317\
    0 -2;46615 -2;46939 -2;47358 -1;47430 -2;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14877 B17088.74;30546 B17088.49;33644 B17088.50;37378 B17088.51;41348 B17088.52;34043 B17\
      088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;39200 B17088.37;45233 B17088.38;41\
      699 B17088.39;45878 B17088.40;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B170\
      88.16;37626 B17088.78;42197 B17088.54;42197 B17088.55;46505 B17088.56;42461 B17088.25;43\
      170 B17088.26;46615 B17088.67;46939 B17088.28;42461 B17088.73;46615 B17088.46;43170 B170\
      88.47;46939 B17088.48;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14876 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1153761) 67108864, degreeTerms% "14876 1;14877 \
    -1;30546 -1;37378 -1;33644 -1;41348 -1;39200 -1;41699 -1;45233 -1;45878 -1;34043 -1;41946 -1;3\
    6500 -1;42649 -1;45422 -1;46444 -1;45943 -1;46773 -1;37626 -1;42197 -2;46505 -1;42461 -2;4317\
    0 -2;46615 -2;46939 -2;47358 -1;47430 -2;47504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14877 B17088.74;30546 B17088.49;33644 B17088.50;37378 B17088.51;41348 B17088.52;34043 B17\
      088.9;36500 B17088.10;41946 B17088.65;42649 B17088.12;39200 B17088.37;45233 B17088.38;41\
      699 B17088.39;45878 B17088.40;45422 B17088.13;45943 B17088.14;46444 B17088.15;46773 B170\
      88.16;37626 B17088.78;42197 B17088.54;42197 B17088.55;46505 B17088.56;42461 B17088.25;43\
      170 B17088.26;46615 B17088.67;46939 B17088.28;42461 B17088.73;46615 B17088.46;43170 B170\
      88.47;46939 B17088.48;47358 B17088.72;47430 B17088.30;47430 B17088.31;47504 B17088.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1837255) 67108864, degreeTerms% "14880 1;14\
    886 -1;26382 -1;30145 -1;30158 -1;36343 -1;33753 -1;36515 -1;41412 -1;42665 -1;33765 -1;41\
    404 -1;36536 -1;42680 -1;45262 -1;45956 -1;45968 -1;46780 -1;37449 -1;41728 -1;41767 -1;46\
    040 -1;42283 -1;43193 -1;46508 -1;46960 -1;42296 -1;46523 -1;43223 -1;46983 -1;47336 -1;47\
    432 -1;47448 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14886 B17088.80;26382 B17088.81;30145 B17088.82;30158 B17088.83;36343 B17088.84;33753 B17088.8\
    5;36515 B17088.86;41412 B17088.87;42665 B17088.88;33765 B17088.89;41404 B17088.90;36536 B17088\
    .91;42680 B17088.92;45262 B17088.93;45956 B17088.94;45968 B17088.95;46780 B17088.96;37449 B170\
    88.97;41728 B17088.98;41767 B17088.99;46040 B17088.100;42283 B17088.101;43193 B17088.102;4650\
    8 B17088.103;46960 B17088.104;42296 B17088.105;46523 B17088.106;43223 B17088.107;46983 B17088.\
    108;47336 B17088.109;47432 B17088.110;47448 B17088.111;47560 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1460765) 67108864, degreeTerms% "14880 1;14\
    885 -1;27118 -1;30145 -1;33983 -1;36343 -1;34195 -1;36515 -1;41975 -1;42665 -1;39045 -1;41\
    404 -1;42007 -1;42680 -1;45456 -1;45956 -1;46574 -1;46780 -1;39358 -1;41728 -1;45369 -1;46\
    040 -1;42560 -1;43193 -1;46660 -1;46960 -1;46235 -1;46523 -1;46735 -1;46983 -1;47366 -1;47\
    432 -1;47505 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14885 B17088.80;27118 B17088.113;30145 B17088.82;33983 B17088.114;36343 B17088.84;34195 B17088\
    .115;36515 B17088.86;41975 B17088.116;42665 B17088.88;39045 B17088.117;41404 B17088.90;42007 B\
    17088.118;42680 B17088.92;45456 B17088.119;45956 B17088.94;46574 B17088.120;46780 B17088.96;39\
    358 B17088.121;41728 B17088.98;45369 B17088.122;46040 B17088.100;42560 B17088.123;43193 B17088\
    .102;46660 B17088.124;46960 B17088.104;46235 B17088.125;46523 B17088.106;46735 B17088.126;4698\
    3 B17088.108;47366 B17088.127;47432 B17088.110;47505 B17088.128;47560 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1642347) 67108864, degreeTerms% "14880 1;1\
    4884 -1;27168 -1;30158 -1;33983 -1;36343 -1;39108 -1;41412 -1;41975 -1;42665 -1;34276 -1;3\
    6536 -1;42007 -1;42680 -1;45516 -1;45968 -1;46574 -1;46780 -1;39426 -1;41767 -1;45369 -1;4\
    6040 -1;46225 -1;46508 -1;46660 -1;46960 -1;42655 -1;43223 -1;46735 -1;46983 -1;47389 -1;4\
    7448 -1;47505 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14884 B17088.80;27168 B17088.129;30158 B17088.83;33983 B17088.114;36343 B17088.84;39108 B17088\
    .130;41412 B17088.87;41975 B17088.116;42665 B17088.88;34276 B17088.131;36536 B17088.91;42007 B\
    17088.118;42680 B17088.92;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;39\
    426 B17088.133;41767 B17088.99;45369 B17088.122;46040 B17088.100;46225 B17088.134;46508 B17088\
    .103;46660 B17088.124;46960 B17088.104;42655 B17088.135;43223 B17088.107;46735 B17088.126;4698\
    3 B17088.108;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1472327) 67108864, degreeTerms% "14880 1;1\
    4883 -1;31059 -1;33753 -1;34195 -1;36515 -1;39108 -1;41412 -1;41975 -1;42665 -1;44216 -1;4\
    5262 -1;45456 -1;45956 -1;45516 -1;45968 -1;46574 -1;46780 -1;40080 -1;42283 -1;42560 -1;4\
    3193 -1;46225 -1;46508 -1;46660 -1;46960 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;4\
    7448 -1;47505 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14883 B17088.80;31059 B17088.137;33753 B17088.85;34195 B17088.115;36515 B17088.86;39108 B17088\
    .130;41412 B17088.87;41975 B17088.116;42665 B17088.88;44216 B17088.138;45262 B17088.93;45456 B\
    17088.119;45956 B17088.94;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;40\
    080 B17088.139;42283 B17088.101;42560 B17088.123;43193 B17088.102;46225 B17088.134;46508 B1708\
    8.103;46660 B17088.124;46960 B17088.104;46656 B17088.140;47336 B17088.109;47366 B17088.127;474\
    32 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1433797) 67108864, degreeTerms% "14880 1;1\
    4882 -1;31067 -1;33765 -1;39045 -1;41404 -1;34276 -1;36536 -1;42007 -1;42680 -1;44216 -1;4\
    5262 -1;45456 -1;45956 -1;45516 -1;45968 -1;46574 -1;46780 -1;40085 -1;42296 -1;46235 -1;4\
    6523 -1;42655 -1;43223 -1;46735 -1;46983 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;4\
    7448 -1;47505 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14882 B17088.80;31067 B17088.141;33765 B17088.89;39045 B17088.117;41404 B17088.90;34276 B17088\
    .131;36536 B17088.91;42007 B17088.118;42680 B17088.92;44216 B17088.138;45262 B17088.93;45456 B\
    17088.119;45956 B17088.94;45516 B17088.132;45968 B17088.95;46574 B17088.120;46780 B17088.96;40\
    085 B17088.142;42296 B17088.105;46235 B17088.125;46523 B17088.106;42655 B17088.135;43223 B1708\
    8.107;46735 B17088.126;46983 B17088.108;46656 B17088.140;47336 B17088.109;47366 B17088.127;474\
    32 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14880 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1326003) 67108864, degreeTerms% "14880 1;1\
    4881 -1;36842 -1;37449 -1;39358 -1;41728 -1;39426 -1;41767 -1;45369 -1;46040 -1;40080 -1;4\
    2283 -1;42560 -1;43193 -1;46225 -1;46508 -1;46660 -1;46960 -1;40085 -1;42296 -1;46235 -1;4\
    6523 -1;42655 -1;43223 -1;46735 -1;46983 -1;46656 -1;47336 -1;47366 -1;47432 -1;47389 -1;4\
    7448 -1;47505 -1;47560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14881 B17088.80;36842 B17088.143;37449 B17088.97;39358 B17088.121;41728 B17088.98;39426 B17088\
    .133;41767 B17088.99;45369 B17088.122;46040 B17088.100;40080 B17088.139;42283 B17088.101;4256\
    0 B17088.123;43193 B17088.102;46225 B17088.134;46508 B17088.103;46660 B17088.124;46960 B17088.\
    104;40085 B17088.142;42296 B17088.105;46235 B17088.125;46523 B17088.106;42655 B17088.135;4322\
    3 B17088.107;46735 B17088.126;46983 B17088.108;46656 B17088.140;47336 B17088.109;47366 B17088.\
    127;47432 B17088.110;47389 B17088.136;47448 B17088.111;47505 B17088.128;47560 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-263171) 16777216, degreeTerms% "14887 1;14891 \
    -1;26383 -1;30146 -2;36344 -1;33754 -2;36517 -2;41405 -2;42666 -2;45263 -1;45957 -2;46781 -1;3\
    7451 -1;41731 -2;46042 -1;42285 -2;43196 -2;46510 -2;46962 -2;47338 -1;47435 -2;47561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14891 B17088.80;26383 B17088.81;30146 B17088.82;30146 B17088.83;36344 B17088.84;33754 B17088.8\
    5;36517 B17088.86;41405 B17088.87;42666 B17088.88;33754 B17088.89;41405 B17088.90;36517 B17088\
    .91;42666 B17088.92;45263 B17088.93;45957 B17088.94;45957 B17088.95;46781 B17088.96;37451 B170\
    88.97;41731 B17088.98;41731 B17088.99;46042 B17088.100;42285 B17088.101;43196 B17088.102;4651\
    0 B17088.103;46962 B17088.104;42285 B17088.105;46510 B17088.106;43196 B17088.107;46962 B17088.\
    108;47338 B17088.144;47435 B17088.110;47435 B17088.145;47561 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-75239) 8388608, degreeTerms% "14887 1;1489\
    0 -1;27123 -1;30146 -1;33987 -1;36344 -1;34204 -1;36517 -1;41980 -2;42666 -2;39052 -1;4140\
    5 -1;45461 -1;45957 -1;46575 -1;46781 -1;39366 -1;41731 -1;45372 -1;46042 -1;42570 -1;4319\
    6 -1;46666 -2;46962 -2;46226 -1;46510 -1;47368 -1;47435 -1;47506 -1;47561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14890 B17088.146;27123 B17088.113;30146 B17088.82;33987 B17088.114;36344 B17088.84;34204 B1708\
    8.115;36517 B17088.86;41980 B17088.116;42666 B17088.88;39052 B17088.117;41405 B17088.90;41980 \
    B17088.118;42666 B17088.92;45461 B17088.119;45957 B17088.94;46575 B17088.120;46781 B17088.96;3\
    9366 B17088.121;41731 B17088.98;45372 B17088.122;46042 B17088.100;42570 B17088.123;43196 B1708\
    8.102;46666 B17088.124;46962 B17088.104;46226 B17088.125;46510 B17088.106;46666 B17088.126;469\
    62 B17088.108;47368 B17088.127;47435 B17088.110;47506 B17088.128;47561 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-75239) 8388608, degreeTerms% "14887 1;1489\
    0 -1;27123 -1;30146 -1;33987 -1;36344 -1;39052 -1;41405 -1;41980 -2;42666 -2;34204 -1;3651\
    7 -1;45461 -1;45957 -1;46575 -1;46781 -1;39366 -1;41731 -1;45372 -1;46042 -1;46226 -1;4651\
    0 -1;46666 -2;46962 -2;42570 -1;43196 -1;47368 -1;47435 -1;47506 -1;47561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14890 B17088.146;27123 B17088.113;30146 B17088.82;33987 B17088.114;36344 B17088.84;34204 B1708\
    8.115;36517 B17088.86;41980 B17088.116;42666 B17088.88;39052 B17088.117;41405 B17088.90;41980 \
    B17088.118;42666 B17088.92;45461 B17088.119;45957 B17088.94;46575 B17088.120;46781 B17088.96;3\
    9366 B17088.121;41731 B17088.98;45372 B17088.122;46042 B17088.100;42570 B17088.123;43196 B1708\
    8.102;46666 B17088.124;46962 B17088.104;46226 B17088.125;46510 B17088.106;46666 B17088.126;469\
    62 B17088.108;47368 B17088.127;47435 B17088.110;47506 B17088.128;47561 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-456423) 67108864, degreeTerms% "14887 1;14889 -\
    1;31060 -1;33754 -1;34204 -1;36517 -1;39052 -1;41405 -1;41980 -1;42666 -1;44217 -1;45263 -1;45\
    461 -2;45957 -2;46575 -1;46781 -1;40081 -1;42285 -1;42570 -1;43196 -1;46226 -1;46510 -1;46666 \
    -1;46962 -1;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;47561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14889 B17088.146;31060 B17088.137;33754 B17088.85;34204 B17088.115;36517 B17088.86;39052 B1708\
    8.130;41405 B17088.87;41980 B17088.116;42666 B17088.88;44217 B17088.138;45263 B17088.93;45461 \
    B17088.119;45957 B17088.94;45461 B17088.132;45957 B17088.95;46575 B17088.120;46781 B17088.96;4\
    0081 B17088.139;42285 B17088.101;42570 B17088.123;43196 B17088.102;46226 B17088.134;46510 B170\
    88.103;46666 B17088.124;46962 B17088.104;46657 B17088.140;47338 B17088.144;47368 B17088.127;47\
    435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-456423) 67108864, degreeTerms% "14887 1;14889 -\
    1;31060 -1;33754 -1;39052 -1;41405 -1;34204 -1;36517 -1;41980 -1;42666 -1;44217 -1;45263 -1;45\
    461 -2;45957 -2;46575 -1;46781 -1;40081 -1;42285 -1;46226 -1;46510 -1;42570 -1;43196 -1;46666 \
    -1;46962 -1;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;47561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14889 B17088.146;31060 B17088.137;33754 B17088.85;34204 B17088.115;36517 B17088.86;39052 B1708\
    8.130;41405 B17088.87;41980 B17088.116;42666 B17088.88;44217 B17088.138;45263 B17088.93;45461 \
    B17088.119;45957 B17088.94;45461 B17088.132;45957 B17088.95;46575 B17088.120;46781 B17088.96;4\
    0081 B17088.139;42285 B17088.101;42570 B17088.123;43196 B17088.102;46226 B17088.134;46510 B170\
    88.103;46666 B17088.124;46962 B17088.104;46657 B17088.140;47338 B17088.144;47368 B17088.127;47\
    435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14887 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (145485) 67108864, degreeTerms% "14887 1;1488\
    8 -1;36844 -1;37451 -1;39366 -2;41731 -2;45372 -1;46042 -1;40081 -2;42285 -2;42570 -2;4319\
    6 -2;46226 -2;46510 -2;46666 -2;46962 -2;46657 -1;47338 -1;47368 -2;47435 -2;47506 -1;4756\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14888 B17088.80;36844 B17088.143;37451 B17088.97;39366 B17088.121;41731 B17088.98;39366 B17088\
    .133;41731 B17088.99;45372 B17088.122;46042 B17088.100;40081 B17088.139;42285 B17088.101;4257\
    0 B17088.123;43196 B17088.102;46226 B17088.134;46510 B17088.103;46666 B17088.124;46962 B17088.\
    104;40081 B17088.142;42285 B17088.105;46226 B17088.125;46510 B17088.106;42570 B17088.135;4319\
    6 B17088.107;46666 B17088.126;46962 B17088.108;46657 B17088.140;47338 B17088.144;47368 B17088.\
    127;47435 B17088.110;47368 B17088.136;47435 B17088.145;47506 B17088.128;47561 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1182437) 67108864, degreeTerms% "14892 1;14\
    898 -1;26384 -1;30147 -1;30160 -1;36345 -1;33741 -1;36516 -1;41413 -1;42667 -1;33767 -1;41\
    406 -1;36538 -1;42683 -1;45264 -1;45958 -1;45970 -1;46783 -1;37450 -1;41730 -1;41768 -1;46\
    041 -1;42275 -1;43194 -1;46509 -1;46961 -1;42297 -1;46525 -1;43225 -1;46986 -1;47337 -1;47\
    434 -1;47450 -1;47562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14898 B17088.80;26384 B17088.81;30147 B17088.82;30160 B17088.83;36345 B17088.84;33741 B17088.8\
    5;36516 B17088.86;41413 B17088.87;42667 B17088.88;33767 B17088.89;41406 B17088.90;36538 B17088\
    .91;42683 B17088.92;45264 B17088.93;45958 B17088.94;45970 B17088.95;46783 B17088.96;37450 B170\
    88.97;41730 B17088.98;41768 B17088.99;46041 B17088.100;42275 B17088.101;43194 B17088.102;4650\
    9 B17088.103;46961 B17088.104;42297 B17088.147;46525 B17088.106;43225 B17088.107;46986 B17088.\
    108;47337 B17088.148;47434 B17088.110;47450 B17088.111;47562 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1480003) 67108864, degreeTerms% "14892 1;14\
    897 -1;27124 -1;30147 -1;33991 -1;36345 -1;34200 -1;36516 -1;41981 -1;42667 -1;39053 -1;41\
    406 -1;42009 -1;42683 -1;45462 -1;45958 -1;46576 -1;46783 -1;39365 -1;41730 -1;45377 -1;46\
    041 -1;42565 -1;43194 -1;46665 -1;46961 -1;46237 -1;46525 -1;46737 -1;46986 -1;47367 -1;47\
    434 -1;47507 -1;47562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14897 B17088.80;27124 B17088.113;30147 B17088.82;33991 B17088.114;36345 B17088.84;34200 B17088\
    .115;36516 B17088.86;41981 B17088.116;42667 B17088.88;39053 B17088.117;41406 B17088.90;42009 B\
    17088.118;42683 B17088.92;45462 B17088.119;45958 B17088.94;46576 B17088.120;46783 B17088.96;39\
    365 B17088.121;41730 B17088.98;45377 B17088.122;46041 B17088.100;42565 B17088.123;43194 B17088\
    .102;46665 B17088.124;46961 B17088.104;46237 B17088.125;46525 B17088.106;46737 B17088.126;4698\
    6 B17088.108;47367 B17088.127;47434 B17088.110;47507 B17088.128;47562 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-95965) 4194304, degreeTerms% "14892 1;1489\
    6 -1;27170 -1;30160 -1;33991 -1;36345 -1;39090 -1;41413 -1;41981 -1;42667 -1;34278 -1;3653\
    8 -1;42009 -1;42683 -1;45518 -1;45970 -1;46576 -1;46783 -1;39427 -1;41768 -1;45377 -1;4604\
    1 -1;46203 -1;46509 -1;46665 -1;46961 -1;42656 -1;43225 -1;46737 -1;46986 -1;47391 -1;4745\
    0 -1;47507 -1;47562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14896 B17088.80;27170 B17088.129;30160 B17088.83;33991 B17088.114;36345 B17088.84;39090 B17088\
    .130;41413 B17088.87;41981 B17088.116;42667 B17088.88;34278 B17088.131;36538 B17088.91;42009 B\
    17088.118;42683 B17088.92;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;39\
    427 B17088.133;41768 B17088.99;45377 B17088.122;46041 B17088.100;46203 B17088.134;46509 B17088\
    .103;46665 B17088.124;46961 B17088.104;42656 B17088.135;43225 B17088.107;46737 B17088.126;4698\
    6 B17088.108;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-531735) 33554432, degreeTerms% "14892 1;14895 -\
    1;31021 -1;33741 -1;34200 -1;36516 -1;39090 -1;41413 -1;41981 -1;42667 -1;44192 -1;45264 -1;45\
    462 -1;45958 -1;45518 -1;45970 -1;46576 -1;46783 -1;40012 -1;42275 -1;42565 -1;43194 -1;46203 \
    -1;46509 -1;46665 -1;46961 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47450 -1;47507 -1;4\
    7562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14895 B17088.80;31021 B17088.137;33741 B17088.85;34200 B17088.115;36516 B17088.86;39090 B17088\
    .130;41413 B17088.87;41981 B17088.116;42667 B17088.88;44192 B17088.138;45264 B17088.93;45462 B\
    17088.119;45958 B17088.94;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;40\
    012 B17088.139;42275 B17088.101;42565 B17088.123;43194 B17088.102;46203 B17088.134;46509 B1708\
    8.103;46665 B17088.124;46961 B17088.104;46641 B17088.140;47337 B17088.148;47367 B17088.127;474\
    34 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-256521) 16777216, degreeTerms% "14892 1;14894 -\
    1;31069 -1;33767 -1;39053 -1;41406 -1;34278 -1;36538 -1;42009 -1;42683 -1;44192 -1;45264 -1;45\
    462 -1;45958 -1;45518 -1;45970 -1;46576 -1;46783 -1;40086 -1;42297 -1;46237 -1;46525 -1;42656 \
    -1;43225 -1;46737 -1;46986 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47450 -1;47507 -1;4\
    7562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14894 B17088.80;31069 B17088.141;33767 B17088.89;39053 B17088.117;41406 B17088.90;34278 B17088\
    .131;36538 B17088.91;42009 B17088.118;42683 B17088.92;44192 B17088.138;45264 B17088.93;45462 B\
    17088.119;45958 B17088.94;45518 B17088.132;45970 B17088.95;46576 B17088.120;46783 B17088.96;40\
    086 B17088.142;42297 B17088.147;46237 B17088.125;46525 B17088.106;42656 B17088.135;43225 B1708\
    8.107;46737 B17088.126;46986 B17088.108;46641 B17088.140;47337 B17088.148;47367 B17088.127;474\
    34 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14892 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1144655) 67108864, degreeTerms% "14892 1;14\
    893 -1;36843 -1;37450 -1;39365 -1;41730 -1;39427 -1;41768 -1;45377 -1;46041 -1;40012 -1;42\
    275 -1;42565 -1;43194 -1;46203 -1;46509 -1;46665 -1;46961 -1;40086 -1;42297 -1;46237 -1;46\
    525 -1;42656 -1;43225 -1;46737 -1;46986 -1;46641 -1;47337 -1;47367 -1;47434 -1;47391 -1;47\
    450 -1;47507 -1;47562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14893 B17088.80;36843 B17088.143;37450 B17088.97;39365 B17088.121;41730 B17088.98;39427 B17088\
    .133;41768 B17088.99;45377 B17088.122;46041 B17088.100;40012 B17088.139;42275 B17088.101;4256\
    5 B17088.123;43194 B17088.102;46203 B17088.134;46509 B17088.103;46665 B17088.124;46961 B17088.\
    104;40086 B17088.142;42297 B17088.147;46237 B17088.125;46525 B17088.106;42656 B17088.135;4322\
    5 B17088.107;46737 B17088.126;46986 B17088.108;46641 B17088.140;47337 B17088.148;47367 B17088.\
    127;47434 B17088.110;47391 B17088.136;47450 B17088.111;47507 B17088.128;47562 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-849345) 67108864, degreeTerms% "14899 1;14\
    905 -1;26385 -1;30148 -1;30159 -1;36346 -1;33756 -1;36519 -1;41414 -1;42669 -1;33742 -1;41\
    405 -1;36527 -1;42681 -1;45265 -1;45959 -1;45969 -1;46784 -1;37452 -1;41732 -1;41756 -1;46\
    044 -1;42287 -1;43197 -1;46513 -1;46964 -1;42276 -1;46510 -1;43206 -1;46973 -1;47339 -1;47\
    437 -1;47449 -1;47563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14905 B17088.80;26385 B17088.81;30148 B17088.82;30159 B17088.83;36346 B17088.84;33756 B17088.8\
    5;36519 B17088.86;41414 B17088.87;42669 B17088.88;33742 B17088.89;41405 B17088.149;36527 B1708\
    8.91;42681 B17088.92;45265 B17088.93;45959 B17088.94;45969 B17088.95;46784 B17088.96;37452 B17\
    088.97;41732 B17088.98;41756 B17088.99;46044 B17088.100;42287 B17088.101;43197 B17088.102;4651\
    3 B17088.103;46964 B17088.104;42276 B17088.105;46510 B17088.150;43206 B17088.107;46973 B17088.\
    108;47339 B17088.151;47437 B17088.110;47449 B17088.145;47563 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1037687) 67108864, degreeTerms% "14899 1;1\
    4904 -1;27125 -1;30148 -1;33992 -1;36346 -1;34206 -1;36519 -1;41982 -1;42669 -1;39049 -1;4\
    1405 -1;42008 -1;42681 -1;45463 -1;45959 -1;46577 -1;46784 -1;39367 -1;41732 -1;45378 -1;4\
    6044 -1;42571 -1;43197 -1;46668 -1;46964 -1;46204 -1;46510 -1;46726 -1;46973 -1;47370 -1;4\
    7437 -1;47508 -1;47563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14904 B17088.80;27125 B17088.113;30148 B17088.82;33992 B17088.114;36346 B17088.84;34206 B17088\
    .115;36519 B17088.86;41982 B17088.116;42669 B17088.88;39049 B17088.117;41405 B17088.149;42008 \
    B17088.118;42681 B17088.92;45463 B17088.119;45959 B17088.94;46577 B17088.120;46784 B17088.96;3\
    9367 B17088.121;41732 B17088.98;45378 B17088.122;46044 B17088.100;42571 B17088.123;43197 B1708\
    8.102;46668 B17088.124;46964 B17088.104;46204 B17088.125;46510 B17088.150;46726 B17088.126;469\
    73 B17088.108;47370 B17088.127;47437 B17088.110;47508 B17088.128;47563 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1135459) 67108864, degreeTerms% "14899 1;1\
    4903 -1;27169 -1;30159 -1;33992 -1;36346 -1;39109 -1;41414 -1;41982 -1;42669 -1;34254 -1;3\
    6527 -1;42008 -1;42681 -1;45517 -1;45969 -1;46577 -1;46784 -1;39422 -1;41756 -1;45378 -1;4\
    6044 -1;46228 -1;46513 -1;46668 -1;46964 -1;42625 -1;43206 -1;46726 -1;46973 -1;47376 -1;4\
    7449 -1;47508 -1;47563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14903 B17088.80;27169 B17088.129;30159 B17088.83;33992 B17088.114;36346 B17088.84;39109 B17088\
    .130;41414 B17088.87;41982 B17088.116;42669 B17088.88;34254 B17088.131;36527 B17088.91;42008 B\
    17088.118;42681 B17088.92;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;39\
    422 B17088.133;41756 B17088.99;45378 B17088.122;46044 B17088.100;46228 B17088.134;46513 B17088\
    .103;46668 B17088.124;46964 B17088.104;42625 B17088.135;43206 B17088.107;46726 B17088.126;4697\
    3 B17088.108;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1075811) 67108864, degreeTerms% "14899 1;1\
    4902 -1;31062 -1;33756 -1;34206 -1;36519 -1;39109 -1;41414 -1;41982 -1;42669 -1;44193 -1;4\
    5265 -1;45463 -1;45959 -1;45517 -1;45969 -1;46577 -1;46784 -1;40082 -1;42287 -1;42571 -1;4\
    3197 -1;46228 -1;46513 -1;46668 -1;46964 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;4\
    7449 -1;47508 -1;47563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14902 B17088.80;31062 B17088.137;33756 B17088.85;34206 B17088.115;36519 B17088.86;39109 B17088\
    .130;41414 B17088.87;41982 B17088.116;42669 B17088.88;44193 B17088.152;45265 B17088.93;45463 B\
    17088.119;45959 B17088.94;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;40\
    082 B17088.139;42287 B17088.101;42571 B17088.123;43197 B17088.102;46228 B17088.134;46513 B1708\
    8.103;46668 B17088.124;46964 B17088.104;46642 B17088.153;47339 B17088.151;47370 B17088.127;474\
    37 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-139975) 8388608, degreeTerms% "14899 1;14901 -\
    1;31022 -1;33742 -1;39049 -1;41405 -1;34254 -1;36527 -1;42008 -1;42681 -1;44193 -1;45265 -1;45\
    463 -1;45959 -1;45517 -1;45969 -1;46577 -1;46784 -1;40013 -1;42276 -1;46204 -1;46510 -1;42625 \
    -1;43206 -1;46726 -1;46973 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;47449 -1;47508 -1;4\
    7563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14901 B17088.80;31022 B17088.141;33742 B17088.89;39049 B17088.117;41405 B17088.149;34254 B1708\
    8.131;36527 B17088.91;42008 B17088.118;42681 B17088.92;44193 B17088.152;45265 B17088.93;45463 \
    B17088.119;45959 B17088.94;45517 B17088.132;45969 B17088.95;46577 B17088.120;46784 B17088.96;4\
    0013 B17088.142;42276 B17088.105;46204 B17088.125;46510 B17088.150;42625 B17088.135;43206 B170\
    88.107;46726 B17088.126;46973 B17088.108;46642 B17088.153;47339 B17088.151;47370 B17088.127;47\
    437 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14899 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-498135) 33554432, degreeTerms% "14899 1;14\
    900 -1;36845 -1;37452 -1;39367 -1;41732 -1;39422 -1;41756 -1;45378 -1;46044 -1;40082 -1;42\
    287 -1;42571 -1;43197 -1;46228 -1;46513 -1;46668 -1;46964 -1;40013 -1;42276 -1;46204 -1;46\
    510 -1;42625 -1;43206 -1;46726 -1;46973 -1;46642 -1;47339 -1;47370 -1;47437 -1;47376 -1;47\
    449 -1;47508 -1;47563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14900 B17088.80;36845 B17088.143;37452 B17088.97;39367 B17088.121;41732 B17088.98;39422 B17088\
    .133;41756 B17088.99;45378 B17088.122;46044 B17088.100;40082 B17088.139;42287 B17088.101;4257\
    1 B17088.123;43197 B17088.102;46228 B17088.134;46513 B17088.103;46668 B17088.124;46964 B17088.\
    104;40013 B17088.142;42276 B17088.105;46204 B17088.125;46510 B17088.150;42625 B17088.135;4320\
    6 B17088.107;46726 B17088.126;46973 B17088.108;46642 B17088.153;47339 B17088.151;47370 B17088.\
    127;47437 B17088.110;47376 B17088.136;47449 B17088.145;47508 B17088.128;47563 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17136
end
end
