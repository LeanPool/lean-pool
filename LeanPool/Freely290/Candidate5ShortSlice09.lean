/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice08

/-! # Candidate 5 short slice 09

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice09Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨7, -2, -1, -1⟩], [⟨6, -5, -1, -1⟩],
    [⟨5, -5, -2, -1⟩], [⟨4, -7, -1, -1⟩], [⟨5, -6, -1, -1⟩], [⟨4, -8, 1, -1⟩],
    [⟨1, -8, -1, -1⟩], [⟨6, -4, -1, -1⟩], [⟨7, -3, 1, -1⟩]]
private def candidate5ShortSlice09Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨7, -1, -1, -1⟩], [⟨4, -7, 0, -1⟩],
    [⟨6, -3, -2, -1⟩], [⟨4, -7, 0, -1⟩, ⟨7, -2, -2, -1⟩],
    [⟨6, -4, -1, -1⟩, ⟨7, -1, -2, -1⟩], [⟨6, -1, -2, -1⟩, ⟨1, -9, 0, -1⟩],
    [⟨4, -7, 0, -1⟩, ⟨1, -9, 0, -1⟩], [⟨4, -7, 0, -1⟩, ⟨1, -9, 0, -1⟩],
    [⟨4, -7, 0, -1⟩, ⟨1, -9, 0, -1⟩], [⟨4, -7, 0, -1⟩], [⟨4, -7, 0, -1⟩],
    [⟨7, -2, 1, -1⟩]]
private def candidate5ShortSlice09Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨7, -1, -1, -1⟩], [⟨6, -1, -3, -1⟩],
    [⟨6, -4, 0, -1⟩], [⟨4, -6, -1, -1⟩, ⟨1, -8, -1, -1⟩],
    [⟨5, -5, -1, -1⟩, ⟨6, -5, -1, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -3, -1, -1⟩],
    [⟨1, -7, -1, -1⟩, ⟨2, -5, -3, -1⟩], [⟨6, -4, 0, -1⟩, ⟨6, -3, -2, -1⟩],
    [⟨6, -4, 0, -1⟩, ⟨4, -3, -3, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -2, -1, -1⟩],
    [⟨6, -4, 0, -1⟩, ⟨6, -6, 1, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -1, -1, -1⟩], [⟨6, -4, 0, -1⟩],
    [⟨6, -5, 1, -1⟩], [⟨7, -2, 1, -1⟩]]
private def candidate5ShortSlice09Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨6, -3, -2, -1⟩], [⟨4, -5, -2, -1⟩],
    [⟨6, 1, -3, -1⟩], [⟨6, -2, -2, -1⟩, ⟨7, -3, 0, -1⟩],
    [⟨6, -3, -1, -1⟩, ⟨7, -1, -2, -1⟩], [⟨6, -1, -2, -1⟩, ⟨7, 0, -2, -1⟩],
    [⟨6, 0, -2, -1⟩, ⟨7, -3, 0, -1⟩], [⟨2, -5, -2, -1⟩, ⟨7, -2, -1, -1⟩],
    [⟨5, -4, -1, -1⟩, ⟨7, -3, 0, -1⟩], [⟨6, -2, -1, -1⟩, ⟨7, -3, 0, -1⟩],
    [⟨4, -3, -2, -1⟩, ⟨7, -3, 0, -1⟩], [⟨6, -4, 1, -1⟩, ⟨7, -3, 0, -1⟩],
    [⟨6, -1, -1, -1⟩, ⟨7, -3, 0, -1⟩], [⟨6, 0, -1, -1⟩], [⟨4, -7, 2, -1⟩],
    [⟨7, -1, 1, -1⟩]]
private def candidate5ShortSlice09Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [],
    [⟨0, -3, -5, -1⟩, ⟨0, -3, -5, -2⟩, ⟨11, 2, -4, -1⟩, ⟨11, -3, -5, -1⟩, ⟨11, 4, -8, -2⟩,
      ⟨11, -2, -7, -1⟩, ⟨0, -14, -5, -2⟩, ⟨11, -7, -8, -2⟩, ⟨11, 0, -11, -1⟩],
    [], [], [], [⟨6, -3, -1, -1⟩], [⟨6, -2, -2, -1⟩], [⟨4, -5, -1, -1⟩, ⟨1, -7, -1, -1⟩],
    [⟨5, -4, -1, -1⟩, ⟨6, -4, -1, -1⟩], [⟨4, -2, -3, -1⟩, ⟨7, -2, -1, -1⟩],
    [⟨1, -6, -1, -1⟩, ⟨6, 1, -3, -1⟩], [⟨6, -2, -1, -1⟩, ⟨7, -2, 1, -1⟩],
    [⟨0, 2, -4, -1⟩, ⟨0, -4, -3, -1⟩, ⟨11, 0, 0, -1⟩, ⟨11, 2, -4, -1⟩, ⟨11, 0, 0, -2⟩,
      ⟨0, -5, -1, -3⟩, ⟨0, -15, -3, -1⟩, ⟨11, -11, 0, -2⟩, ⟨0, 0, -11, -1⟩,
      ⟨0, -13, -7, -1⟩, ⟨0, 0, -11, -2⟩, ⟨0, -16, -1, -3⟩, ⟨22, 0, 0, -1⟩,
      ⟨22, -4, -3, -1⟩, ⟨22, -11, 0, -1⟩, ⟨22, -9, -4, -1⟩, ⟨22, 4, -8, -1⟩,
      ⟨22, -5, -1, -3⟩],
    [⟨6, -3, 1, -1⟩, ⟨7, -1, -1, -1⟩], [⟨3, -5, -1, -1⟩, ⟨6, -1, -2, -1⟩],
    [⟨6, -1, -1, -1⟩, ⟨7, 0, -1, -1⟩], [⟨5, -3, -1, -1⟩, ⟨6, -3, -1, -1⟩],
    [⟨6, 0, -1, -1⟩, ⟨1, -8, 1, -1⟩], [⟨6, -4, 2, -1⟩], [⟨6, -4, 1, -1⟩], [], [], [],
    [⟨0, -5, -1, -1⟩, ⟨0, -7, 3, -2⟩, ⟨11, 0, 0, -1⟩, ⟨11, -5, -1, -1⟩, ⟨11, 0, 0, -2⟩,
      ⟨11, -4, -3, -1⟩, ⟨0, -18, 3, -2⟩, ⟨11, -11, 0, -2⟩, ⟨11, -2, -7, -1⟩]]
private def candidate5ShortSlice09Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨6, -2, -2, -1⟩], [⟨4, -4, -2, -1⟩],
    [⟨6, 2, -3, -1⟩], [⟨6, -1, -2, -1⟩, ⟨7, -2, 0, -1⟩],
    [⟨6, -2, -1, -1⟩, ⟨7, 0, -2, -1⟩], [⟨6, 0, -2, -1⟩, ⟨7, 1, -2, -1⟩],
    [⟨6, 1, -2, -1⟩, ⟨7, -2, 0, -1⟩], [⟨2, -4, -2, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨5, -3, -1, -1⟩, ⟨7, -2, 0, -1⟩], [⟨6, -1, -1, -1⟩, ⟨7, -2, 0, -1⟩],
    [⟨4, -2, -2, -1⟩, ⟨7, -2, 0, -1⟩], [⟨6, -3, 1, -1⟩, ⟨7, -2, 0, -1⟩],
    [⟨6, 0, -1, -1⟩, ⟨7, -2, 0, -1⟩], [⟨6, 1, -1, -1⟩], [⟨4, -6, 2, -1⟩], [⟨7, 0, 1, -1⟩]]
private def candidate5ShortSlice09Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨7, 1, -1, -1⟩], [⟨6, 1, -3, -1⟩],
    [⟨6, -2, 0, -1⟩], [⟨4, -4, -1, -1⟩, ⟨1, -6, -1, -1⟩],
    [⟨5, -3, -1, -1⟩, ⟨6, -3, -1, -1⟩], [⟨6, -2, 0, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨1, -5, -1, -1⟩, ⟨2, -3, -3, -1⟩], [⟨6, -2, 0, -1⟩, ⟨6, -1, -2, -1⟩],
    [⟨6, -2, 0, -1⟩, ⟨4, -1, -3, -1⟩], [⟨6, -2, 0, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨6, -2, 0, -1⟩, ⟨6, -4, 1, -1⟩], [⟨6, -2, 0, -1⟩, ⟨7, 1, -1, -1⟩], [⟨6, -2, 0, -1⟩],
    [⟨6, -3, 1, -1⟩], [⟨7, 0, 1, -1⟩]]
private def candidate5ShortSlice09Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨7, 2, -1, -1⟩], [⟨4, -4, 0, -1⟩],
    [⟨6, 0, -2, -1⟩], [⟨4, -4, 0, -1⟩, ⟨7, 1, -2, -1⟩], [⟨6, -1, -1, -1⟩, ⟨7, 2, -2, -1⟩],
    [⟨6, 2, -2, -1⟩, ⟨1, -6, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨1, -6, 0, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨1, -6, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨1, -6, 0, -1⟩], [⟨4, -4, 0, -1⟩],
    [⟨4, -4, 0, -1⟩], [⟨7, 1, 1, -1⟩]]
private def candidate5ShortSlice09Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨7, 2, -1, -1⟩],
    [⟨6, -1, -1, -1⟩], [⟨5, -1, -2, -1⟩], [⟨4, -3, -1, -1⟩], [⟨5, -2, -1, -1⟩],
    [⟨4, -4, 1, -1⟩], [⟨1, -4, -1, -1⟩], [⟨6, 0, -1, -1⟩], [⟨7, 1, 1, -1⟩]]
private def candidate5ShortSlice09Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice09Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice09Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice09Band0, candidate5ShortSlice09Band1, candidate5ShortSlice09Band2,
    candidate5ShortSlice09Band3, candidate5ShortSlice09Band4, candidate5ShortSlice09Band5,
    candidate5ShortSlice09Band6, candidate5ShortSlice09Band7, candidate5ShortSlice09Band8,
    candidate5ShortSlice09Band9, candidate5ShortSlice09Band10,
    candidate5ShortSlice09Band11, candidate5ShortSlice09Band12,
    candidate5ShortSlice09Band13, candidate5ShortSlice09Band14,
    candidate5ShortSlice09Band15, candidate5ShortSlice09Band16,
    candidate5ShortSlice09Band17, candidate5ShortSlice09Band18]

private def candidate5ShortSlice09Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice09Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice09_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (9, j, t) (candidate5ShortSlice09Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice09 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (9, j, t) w = true :=
  ⟨_, candidate5ShortSlice09_checked j t⟩

end Freely290
