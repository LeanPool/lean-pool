/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice11

/-! # Candidate 5 short slice 12

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice12Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band5 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨2, -8, -1, -1⟩], [⟨5, -7, -1, -1⟩],
    [⟨6, -5, -2, -1⟩], [⟨8, -3, -1, -1⟩], [⟨8, -4, 0, -1⟩], [⟨8, -4, 0, -1⟩],
    [⟨8, -4, 0, -1⟩], [⟨8, -4, 0, -1⟩]]
private def candidate5ShortSlice12Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨8, -2, -2, -1⟩], [⟨8, -3, -1, -1⟩],
    [⟨8, 0, -2, -1⟩], [⟨8, -2, 1, -1⟩], [⟨3, -6, -2, -1⟩], [⟨8, -2, -1, -1⟩],
    [⟨7, -2, -2, -1⟩], [⟨8, -1, -1, -1⟩], [⟨7, 0, -2, -1⟩], [⟨6, -5, -1, -1⟩],
    [⟨8, -4, 2, -1⟩]]
private def candidate5ShortSlice12Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨2, -7, -1, -1⟩], [⟨5, -6, -1, -1⟩],
    [⟨8, 0, -2, -1⟩], [⟨8, -2, -1, -1⟩], [⟨6, -5, -1, -1⟩, ⟨9, 0, -1, -1⟩],
    [⟨7, -2, -2, -1⟩, ⟨7, -5, -1, -1⟩], [⟨8, -1, -1, -1⟩, ⟨7, -6, 1, -1⟩],
    [⟨8, 0, -1, -1⟩, ⟨9, -1, 1, -1⟩], [⟨8, -3, 1, -1⟩], [⟨8, -2, 2, -1⟩],
    [⟨7, -3, -1, -1⟩], [⟨2, -8, 1, -1⟩]]
private def candidate5ShortSlice12Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨8, -2, 0, -1⟩], [⟨8, -2, -1, -1⟩],
    [⟨8, 0, -2, -1⟩], [⟨8, -2, 0, -1⟩], [⟨7, -2, -2, -1⟩, ⟨9, 0, -1, -1⟩],
    [⟨8, -1, -1, -1⟩, ⟨5, -5, -2, -1⟩], [⟨8, -2, 0, -1⟩, ⟨9, -1, 0, -1⟩],
    [⟨8, -2, 0, -1⟩, ⟨9, -1, 0, -1⟩], [⟨8, -2, 0, -1⟩, ⟨9, -1, 0, -1⟩], [⟨8, -2, 0, -1⟩],
    [⟨8, -2, 0, -1⟩], [⟨8, -2, 0, -1⟩], [⟨8, -2, 0, -1⟩]]
private def candidate5ShortSlice12Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨2, -6, -1, -1⟩], [⟨5, -5, -1, -1⟩],
    [⟨8, 1, -2, -1⟩], [⟨8, -1, -1, -1⟩], [⟨6, -4, -1, -1⟩, ⟨9, 1, -1, -1⟩],
    [⟨7, -1, -2, -1⟩, ⟨7, -4, -1, -1⟩], [⟨8, 0, -1, -1⟩, ⟨7, -5, 1, -1⟩],
    [⟨8, 1, -1, -1⟩, ⟨9, 0, 1, -1⟩], [⟨8, -2, 1, -1⟩], [⟨8, -1, 2, -1⟩],
    [⟨7, -2, -1, -1⟩], [⟨2, -7, 1, -1⟩]]
private def candidate5ShortSlice12Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨8, 0, -2, -1⟩], [⟨8, -1, -1, -1⟩],
    [⟨8, 2, -2, -1⟩], [⟨8, 0, 1, -1⟩], [⟨3, -4, -2, -1⟩], [⟨8, 0, -1, -1⟩],
    [⟨7, 0, -2, -1⟩], [⟨8, 1, -1, -1⟩], [⟨7, 2, -2, -1⟩], [⟨6, -3, -1, -1⟩],
    [⟨8, -2, 2, -1⟩]]
private def candidate5ShortSlice12Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨2, -5, -1, -1⟩],
    [⟨5, -4, -1, -1⟩], [⟨6, -2, -2, -1⟩], [⟨8, 0, -1, -1⟩], [⟨8, -1, 0, -1⟩],
    [⟨8, -1, 0, -1⟩], [⟨8, -1, 0, -1⟩], [⟨8, -1, 0, -1⟩]]
private def candidate5ShortSlice12Band13 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice12Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice12Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice12Band0, candidate5ShortSlice12Band1, candidate5ShortSlice12Band2,
    candidate5ShortSlice12Band3, candidate5ShortSlice12Band4, candidate5ShortSlice12Band5,
    candidate5ShortSlice12Band6, candidate5ShortSlice12Band7, candidate5ShortSlice12Band8,
    candidate5ShortSlice12Band9, candidate5ShortSlice12Band10,
    candidate5ShortSlice12Band11, candidate5ShortSlice12Band12,
    candidate5ShortSlice12Band13, candidate5ShortSlice12Band14,
    candidate5ShortSlice12Band15, candidate5ShortSlice12Band16,
    candidate5ShortSlice12Band17, candidate5ShortSlice12Band18]

private def candidate5ShortSlice12Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice12Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice12_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (12, j, t) (candidate5ShortSlice12Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice12 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (12, j, t) w = true :=
  ⟨_, candidate5ShortSlice12_checked j t⟩

end Freely290
