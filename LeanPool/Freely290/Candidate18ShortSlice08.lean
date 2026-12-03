/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate18ShortSlice07

/-! # Candidate 18 short slice 08

Finite checks and representation data for escalation candidate 18.
-/


@[expose] public section
namespace Freely290

private def candidate18ShortSlice08Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice08Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice08Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice08Band3 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨8, 1, -1, -1⟩], [⟨5, -5, -2, -1⟩], [⟨6, 3, -1, -1⟩],
    [⟨10, -2, 0, -1⟩], [⟨10, -2, 0, -1⟩], [⟨10, -2, 0, -1⟩]]
private def candidate18ShortSlice08Band4 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [⟨10, 0, 0, -1⟩], [⟨1, -7, -1, -1⟩, ⟨9, 4, 0, -1⟩],
    [⟨8, -3, -1, -1⟩, ⟨10, -1, -1, -1⟩], [⟨5, 2, -2, -1⟩, ⟨9, -4, -1, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, 4, 0, -1⟩], [⟨10, 0, 0, -1⟩, ⟨9, 4, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, 4, 0, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [⟨8, -3, -1, -1⟩], [⟨10, -1, 0, -1⟩, ⟨10, 0, -1, -1⟩],
    [⟨6, -5, -1, -1⟩, ⟨10, -1, -1, -1⟩], [⟨4, -6, -1, -1⟩, ⟨8, -2, -2, -1⟩],
    [⟨10, -1, 0, -1⟩, ⟨8, -1, -2, -1⟩], [⟨10, -1, 0, -1⟩, ⟨6, -5, -2, -1⟩],
    [⟨10, -1, 0, -1⟩, ⟨9, 2, -1, -1⟩], [⟨10, -1, 0, -1⟩, ⟨2, 6, -1, -1⟩],
    [⟨10, -1, 0, -1⟩]]
private def candidate18ShortSlice08Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [⟨6, 2, -2, -1⟩], [⟨7, -4, -1, -1⟩, ⟨5, -6, -2, -1⟩],
    [⟨2, -6, -2, -1⟩, ⟨10, -1, -1, -1⟩],
    [⟨3, 4, -2, -1⟩, ⟨8, -2, -2, -1⟩, ⟨12, -2, -1, -1⟩],
    [⟨5, -4, -2, -1⟩, ⟨8, 0, -2, -1⟩, ⟨3, 7, -2, -1⟩, ⟨10, 2, -2, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨10, -4, 0, -1⟩, ⟨10, -7, 1, -1⟩, ⟨14, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨10, -4, 0, -1⟩, ⟨11, -4, -1, -1⟩, ⟨14, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨10, -4, 0, -1⟩], [⟨10, 0, 0, -1⟩, ⟨10, -4, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨10, -4, 0, -1⟩]]
private def candidate18ShortSlice08Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [⟨8, 2, -1, -1⟩], [⟨6, -3, -2, -1⟩, ⟨10, -1, -1, -1⟩],
    [⟨6, 4, -1, -1⟩, ⟨10, 0, -1, -1⟩],
    [⟨4, 5, -1, -1⟩, ⟨3, -7, 0, -1⟩, ⟨5, 5, -3, -1⟩, ⟨8, -7, -1, -1⟩],
    [⟨8, -2, -1, -1⟩, ⟨8, -1, -2, -1⟩, ⟨12, 1, -1, -1⟩, ⟨12, 2, -1, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨3, -7, 0, -1⟩, ⟨15, -1, 1, -1⟩, ⟨14, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨3, -7, 0, -1⟩, ⟨12, -1, -1, -1⟩, ⟨14, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨3, -7, 0, -1⟩], [⟨10, 0, 0, -1⟩, ⟨3, -7, 0, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [⟨5, -4, -2, -1⟩, ⟨10, -1, -1, -1⟩], [⟨1, -6, -1, -1⟩, ⟨8, -2, -2, -1⟩],
    [⟨8, -2, -1, -1⟩, ⟨10, 0, -1, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, -3, -1, -1⟩, ⟨14, -3, 1, -1⟩, ⟨2, 8, -2, -1⟩],
    [⟨6, -2, -2, -1⟩, ⟨0, -7, -1, -1⟩, ⟨7, -7, -1, -1⟩, ⟨9, 4, -2, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨11, -2, 0, -1⟩, ⟨12, -1, -1, -1⟩, ⟨14, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨11, -2, 0, -1⟩, ⟨15, -1, 1, -1⟩], [⟨10, 0, 0, -1⟩, ⟨11, -2, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨11, -2, 0, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [⟨8, -2, -1, -1⟩], [⟨10, 0, 0, -1⟩, ⟨10, 1, -1, -1⟩],
    [⟨6, -4, -1, -1⟩, ⟨10, 0, -1, -1⟩], [⟨4, -5, -1, -1⟩, ⟨8, -1, -2, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨8, 0, -2, -1⟩], [⟨10, 0, 0, -1⟩, ⟨6, -4, -2, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, 3, -1, -1⟩], [⟨10, 0, 0, -1⟩, ⟨2, 7, -1, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [⟨5, 4, -2, -1⟩], [⟨7, -3, -1, -1⟩, ⟨8, 2, -2, -1⟩],
    [⟨6, -2, -2, -1⟩, ⟨10, 0, -1, -1⟩], [⟨10, 0, 0, -1⟩, ⟨6, -4, -2, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, -4, 0, -1⟩], [⟨10, 0, 0, -1⟩, ⟨9, -4, 0, -1⟩],
    [⟨10, 0, 0, -1⟩, ⟨9, -4, 0, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [⟨8, 3, -1, -1⟩], [⟨5, -3, -2, -1⟩], [⟨6, 5, -1, -1⟩], [⟨10, 0, 0, -1⟩],
    [⟨10, 0, 0, -1⟩], [⟨10, 0, 0, -1⟩]]
private def candidate18ShortSlice08Band12 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice08Band13 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate18ShortSlice08Band14 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate18ShortSlice08Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate18ShortSlice08Band0, candidate18ShortSlice08Band1,
    candidate18ShortSlice08Band2, candidate18ShortSlice08Band3,
    candidate18ShortSlice08Band4, candidate18ShortSlice08Band5,
    candidate18ShortSlice08Band6, candidate18ShortSlice08Band7,
    candidate18ShortSlice08Band8, candidate18ShortSlice08Band9,
    candidate18ShortSlice08Band10, candidate18ShortSlice08Band11,
    candidate18ShortSlice08Band12, candidate18ShortSlice08Band13,
    candidate18ShortSlice08Band14]

private def candidate18ShortSlice08Data (j : Fin 15) (t : Fin 23) :=
  (candidate18ShortSlice08Rows.getD j.val #[]).getD t.val []
private theorem candidate18ShortSlice08_checked :
    ∀ j : Fin 15,
      ∀ t : Fin 23,
        candidate18ShortCheck (8, j, t) (candidate18ShortSlice08Data j t) = true :=
  by decide +kernel

theorem candidate18ShortSlice08 (j : Fin 15) (t : Fin 23) :
    ∃ w, candidate18ShortCheck (8, j, t) w = true :=
  ⟨_, candidate18ShortSlice08_checked j t⟩

end Freely290
