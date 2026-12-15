/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice05

/-! # Candidate 5 short slice 06

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice06Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band5 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨-1, -8, -1, -1⟩], [⟨2, -7, -1, -1⟩],
    [⟨3, -5, -2, -1⟩], [⟨5, -3, -1, -1⟩], [⟨5, -4, 0, -1⟩], [⟨5, -4, 0, -1⟩],
    [⟨5, -4, 0, -1⟩], [⟨5, -4, 0, -1⟩]]
private def candidate5ShortSlice06Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨5, -2, -2, -1⟩], [⟨5, -3, -1, -1⟩],
    [⟨5, 0, -2, -1⟩], [⟨5, -2, 1, -1⟩], [⟨0, -6, -2, -1⟩], [⟨5, -2, -1, -1⟩],
    [⟨4, -2, -2, -1⟩], [⟨5, -1, -1, -1⟩], [⟨4, 0, -2, -1⟩], [⟨3, -5, -1, -1⟩],
    [⟨5, -4, 2, -1⟩]]
private def candidate5ShortSlice06Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨-1, -7, -1, -1⟩], [⟨2, -6, -1, -1⟩],
    [⟨5, 0, -2, -1⟩], [⟨5, -2, -1, -1⟩], [⟨3, -5, -1, -1⟩, ⟨6, 0, -1, -1⟩],
    [⟨4, -2, -2, -1⟩, ⟨4, -5, -1, -1⟩], [⟨5, -1, -1, -1⟩, ⟨4, -6, 1, -1⟩],
    [⟨5, 0, -1, -1⟩, ⟨6, -1, 1, -1⟩], [⟨5, -3, 1, -1⟩], [⟨5, -2, 2, -1⟩],
    [⟨4, -3, -1, -1⟩], [⟨-1, -8, 1, -1⟩]]
private def candidate5ShortSlice06Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨5, -2, 0, -1⟩], [⟨5, -2, -1, -1⟩],
    [⟨5, 0, -2, -1⟩], [⟨5, -2, 0, -1⟩], [⟨4, -2, -2, -1⟩, ⟨6, 0, -1, -1⟩],
    [⟨5, -1, -1, -1⟩, ⟨2, -5, -2, -1⟩], [⟨5, -2, 0, -1⟩, ⟨6, -1, 0, -1⟩],
    [⟨5, -2, 0, -1⟩, ⟨6, -1, 0, -1⟩], [⟨5, -2, 0, -1⟩, ⟨6, -1, 0, -1⟩], [⟨5, -2, 0, -1⟩],
    [⟨5, -2, 0, -1⟩], [⟨5, -2, 0, -1⟩], [⟨5, -2, 0, -1⟩]]
private def candidate5ShortSlice06Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨-1, -6, -1, -1⟩], [⟨2, -5, -1, -1⟩],
    [⟨5, 1, -2, -1⟩], [⟨5, -1, -1, -1⟩], [⟨3, -4, -1, -1⟩, ⟨6, 1, -1, -1⟩],
    [⟨4, -1, -2, -1⟩, ⟨4, -4, -1, -1⟩], [⟨5, 0, -1, -1⟩, ⟨4, -5, 1, -1⟩],
    [⟨5, 1, -1, -1⟩, ⟨6, 0, 1, -1⟩], [⟨5, -2, 1, -1⟩], [⟨5, -1, 2, -1⟩],
    [⟨4, -2, -1, -1⟩], [⟨-1, -7, 1, -1⟩]]
private def candidate5ShortSlice06Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨5, 0, -2, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨5, 2, -2, -1⟩], [⟨5, 0, 1, -1⟩], [⟨0, -4, -2, -1⟩], [⟨5, 0, -1, -1⟩],
    [⟨4, 0, -2, -1⟩], [⟨5, 1, -1, -1⟩], [⟨4, 2, -2, -1⟩], [⟨3, -3, -1, -1⟩],
    [⟨5, -2, 2, -1⟩]]
private def candidate5ShortSlice06Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨-1, -5, -1, -1⟩],
    [⟨2, -4, -1, -1⟩], [⟨3, -2, -2, -1⟩], [⟨5, 0, -1, -1⟩], [⟨5, -1, 0, -1⟩],
    [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩]]
private def candidate5ShortSlice06Band13 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice06Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice06Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice06Band0, candidate5ShortSlice06Band1, candidate5ShortSlice06Band2,
    candidate5ShortSlice06Band3, candidate5ShortSlice06Band4, candidate5ShortSlice06Band5,
    candidate5ShortSlice06Band6, candidate5ShortSlice06Band7, candidate5ShortSlice06Band8,
    candidate5ShortSlice06Band9, candidate5ShortSlice06Band10,
    candidate5ShortSlice06Band11, candidate5ShortSlice06Band12,
    candidate5ShortSlice06Band13, candidate5ShortSlice06Band14,
    candidate5ShortSlice06Band15, candidate5ShortSlice06Band16,
    candidate5ShortSlice06Band17, candidate5ShortSlice06Band18]

private def candidate5ShortSlice06Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice06Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice06_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (6, j, t) (candidate5ShortSlice06Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice06 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (6, j, t) w = true :=
  ⟨_, candidate5ShortSlice06_checked j t⟩

end Freely290
