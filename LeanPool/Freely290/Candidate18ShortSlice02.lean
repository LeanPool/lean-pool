/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate18ShortSlice01

/-! # Candidate 18 short slice 02

Finite checks and representation data for escalation candidate 18.
-/


@[expose] public section
namespace Freely290

private def candidate18ShortSlice02Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice02Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice02Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice02Band3 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨5, 1, -1, -1⟩],
    [⟨2, -5, -2, -1⟩], [⟨3, 3, -1, -1⟩], [⟨7, -2, 0, -1⟩], [⟨7, -2, 0, -1⟩],
    [⟨7, -2, 0, -1⟩]]
private def candidate18ShortSlice02Band4 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [⟨7, 0, 0, -1⟩],
    [⟨-2, -7, -1, -1⟩, ⟨6, 4, 0, -1⟩], [⟨5, -3, -1, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨2, 2, -2, -1⟩, ⟨6, -4, -1, -1⟩], [⟨7, 0, 0, -1⟩, ⟨6, 4, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨6, 4, 0, -1⟩], [⟨7, 0, 0, -1⟩, ⟨6, 4, 0, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨5, -3, -1, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨7, 0, -1, -1⟩], [⟨3, -5, -1, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨1, -6, -1, -1⟩, ⟨5, -2, -2, -1⟩], [⟨7, -1, 0, -1⟩, ⟨5, -1, -2, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨3, -5, -2, -1⟩], [⟨7, -1, 0, -1⟩, ⟨6, 2, -1, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨-1, 6, -1, -1⟩], [⟨7, -1, 0, -1⟩]]
private def candidate18ShortSlice02Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨3, 2, -2, -1⟩],
    [⟨4, -4, -1, -1⟩, ⟨2, -6, -2, -1⟩], [⟨-1, -6, -2, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨0, 4, -2, -1⟩, ⟨5, -2, -2, -1⟩, ⟨9, -2, -1, -1⟩],
    [⟨2, -4, -2, -1⟩, ⟨5, 0, -2, -1⟩, ⟨0, 7, -2, -1⟩, ⟨7, 2, -2, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨7, -4, 0, -1⟩, ⟨7, -7, 1, -1⟩, ⟨11, 0, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨7, -4, 0, -1⟩, ⟨8, -4, -1, -1⟩, ⟨11, 0, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨7, -4, 0, -1⟩], [⟨7, 0, 0, -1⟩, ⟨7, -4, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨7, -4, 0, -1⟩]]
private def candidate18ShortSlice02Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨5, 2, -1, -1⟩],
    [⟨3, -3, -2, -1⟩, ⟨7, -1, -1, -1⟩], [⟨3, 4, -1, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨1, 5, -1, -1⟩, ⟨0, -7, 0, -1⟩, ⟨2, 5, -3, -1⟩, ⟨5, -7, -1, -1⟩],
    [⟨5, -2, -1, -1⟩, ⟨5, -1, -2, -1⟩, ⟨9, 1, -1, -1⟩, ⟨9, 2, -1, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨0, -7, 0, -1⟩, ⟨12, -1, 1, -1⟩, ⟨11, 0, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨0, -7, 0, -1⟩, ⟨9, -1, -1, -1⟩, ⟨11, 0, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨0, -7, 0, -1⟩], [⟨7, 0, 0, -1⟩, ⟨0, -7, 0, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨2, -4, -2, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨-2, -6, -1, -1⟩, ⟨5, -2, -2, -1⟩], [⟨5, -2, -1, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨6, -3, -1, -1⟩, ⟨11, -3, 1, -1⟩, ⟨-1, 8, -2, -1⟩],
    [⟨3, -2, -2, -1⟩, ⟨-3, -7, -1, -1⟩, ⟨4, -7, -1, -1⟩, ⟨6, 4, -2, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨8, -2, 0, -1⟩, ⟨9, -1, -1, -1⟩, ⟨11, 0, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨8, -2, 0, -1⟩, ⟨12, -1, 1, -1⟩], [⟨7, 0, 0, -1⟩, ⟨8, -2, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨8, -2, 0, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨5, -2, -1, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨7, 1, -1, -1⟩], [⟨3, -4, -1, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨1, -5, -1, -1⟩, ⟨5, -1, -2, -1⟩], [⟨7, 0, 0, -1⟩, ⟨5, 0, -2, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨3, -4, -2, -1⟩], [⟨7, 0, 0, -1⟩, ⟨6, 3, -1, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨-1, 7, -1, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨2, 4, -2, -1⟩],
    [⟨4, -3, -1, -1⟩, ⟨5, 2, -2, -1⟩], [⟨3, -2, -2, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨3, -4, -2, -1⟩], [⟨7, 0, 0, -1⟩, ⟨6, -4, 0, -1⟩],
    [⟨7, 0, 0, -1⟩, ⟨6, -4, 0, -1⟩], [⟨7, 0, 0, -1⟩, ⟨6, -4, 0, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨5, 3, -1, -1⟩], [⟨2, -3, -2, -1⟩],
    [⟨3, 5, -1, -1⟩], [⟨7, 0, 0, -1⟩], [⟨7, 0, 0, -1⟩], [⟨7, 0, 0, -1⟩]]
private def candidate18ShortSlice02Band12 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice02Band13 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice02Band14 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate18ShortSlice02Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate18ShortSlice02Band0, candidate18ShortSlice02Band1,
    candidate18ShortSlice02Band2, candidate18ShortSlice02Band3,
    candidate18ShortSlice02Band4, candidate18ShortSlice02Band5,
    candidate18ShortSlice02Band6, candidate18ShortSlice02Band7,
    candidate18ShortSlice02Band8, candidate18ShortSlice02Band9,
    candidate18ShortSlice02Band10, candidate18ShortSlice02Band11,
    candidate18ShortSlice02Band12, candidate18ShortSlice02Band13,
    candidate18ShortSlice02Band14]

private def candidate18ShortSlice02Data (j : Fin 15) (t : Fin 23) :=
  (candidate18ShortSlice02Rows.getD j.val #[]).getD t.val []
private theorem candidate18ShortSlice02_checked :
    ∀ j : Fin 15,
      ∀ t : Fin 23,
        candidate18ShortCheck (2, j, t) (candidate18ShortSlice02Data j t) = true :=
  by decide +kernel

theorem candidate18ShortSlice02 (j : Fin 15) (t : Fin 23) :
    ∃ w, candidate18ShortCheck (2, j, t) w = true :=
  ⟨_, candidate18ShortSlice02_checked j t⟩

end Freely290
