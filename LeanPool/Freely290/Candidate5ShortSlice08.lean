/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice07

/-! # Candidate 5 short slice 08

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice08Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨4, -6, -2, -1⟩], [⟨6, -4, -1, -1⟩],
    [⟨3, -8, 0, -1⟩], [⟨5, -4, -2, -1⟩], [⟨3, -8, 0, -1⟩], [⟨3, -8, 0, -1⟩],
    [⟨3, -8, 0, -1⟩], [⟨3, -8, 0, -1⟩], [⟨3, -8, 0, -1⟩]]
private def candidate5ShortSlice08Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨0, -8, -1, -1⟩], [⟨3, -7, -1, -1⟩],
    [⟨6, -1, -2, -1⟩], [⟨6, -3, -1, -1⟩], [⟨4, -6, -1, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨5, -3, -2, -1⟩, ⟨5, -6, -1, -1⟩], [⟨6, -2, -1, -1⟩, ⟨5, -7, 1, -1⟩],
    [⟨6, -1, -1, -1⟩, ⟨7, -2, 1, -1⟩], [⟨6, -4, 1, -1⟩], [⟨6, -3, 2, -1⟩],
    [⟨5, -4, -1, -1⟩], [⟨0, -9, 1, -1⟩]]
private def candidate5ShortSlice08Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨3, -6, -2, -1⟩], [⟨6, -2, -2, -1⟩],
    [⟨4, -6, 0, -1⟩], [⟨6, 0, -2, -1⟩, ⟨7, -1, 0, -1⟩], [⟨4, -6, 0, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨6, -2, -1, -1⟩, ⟨0, -7, -2, -1⟩], [⟨4, -4, -2, -1⟩, ⟨6, -4, -1, -1⟩],
    [⟨4, -6, 0, -1⟩, ⟨7, -1, 0, -1⟩], [⟨4, -6, 0, -1⟩, ⟨7, -1, 0, -1⟩],
    [⟨4, -6, 0, -1⟩, ⟨7, -1, 0, -1⟩], [⟨4, -6, 0, -1⟩, ⟨7, -1, 0, -1⟩],
    [⟨4, -6, 0, -1⟩, ⟨7, -1, 0, -1⟩], [⟨4, -6, 0, -1⟩], [⟨6, -4, 1, -1⟩],
    [⟨4, -6, 0, -1⟩]]
private def candidate5ShortSlice08Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨6, -2, -2, -1⟩], [⟨5, -2, -3, -1⟩],
    [⟨6, -1, -2, -1⟩], [⟨6, -2, -1, -1⟩, ⟨7, -1, -1, -1⟩],
    [⟨4, -5, -1, -1⟩, ⟨7, 0, -1, -1⟩], [⟨6, -2, 0, -1⟩, ⟨5, -5, -1, -1⟩],
    [⟨6, -1, -1, -1⟩, ⟨6, -4, 1, -1⟩], [⟨6, 0, -1, -1⟩, ⟨4, -5, 3, -1⟩],
    [⟨6, -2, 0, -1⟩, ⟨4, -2, -3, -1⟩], [⟨6, -2, 0, -1⟩, ⟨6, -3, -1, -1⟩],
    [⟨6, -2, 0, -1⟩, ⟨5, -6, 1, -1⟩], [⟨6, -2, 0, -1⟩, ⟨0, -7, -1, -1⟩],
    [⟨6, -2, 0, -1⟩, ⟨3, -6, -1, -1⟩], [⟨6, -2, 0, -1⟩], [⟨3, -7, 1, -1⟩],
    [⟨0, -8, 1, -1⟩]]
private def candidate5ShortSlice08Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨4, -3, -3, -1⟩], [⟨4, -4, -2, -1⟩],
    [⟨6, 0, -2, -1⟩, ⟨5, -5, 0, -1⟩], [⟨3, 0, -4, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨6, -1, -1, -1⟩, ⟨5, -5, 0, -1⟩], [⟨3, -4, -2, -1⟩, ⟨6, -3, -1, -1⟩],
    [⟨6, 0, -1, -1⟩, ⟨6, -1, -2, -1⟩], [⟨0, 2, -4, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨4, -4, -1, -1⟩, ⟨5, -5, 0, -1⟩], [⟨4, -2, -2, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨6, -2, 1, -1⟩, ⟨5, -5, 0, -1⟩], [⟨0, -4, -2, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨5, -2, -1, -1⟩, ⟨5, -5, 0, -1⟩], [⟨4, -6, 2, -1⟩], [⟨6, -3, 1, -1⟩]]
private def candidate5ShortSlice08Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨6, -1, -2, -1⟩], [⟨5, -1, -3, -1⟩],
    [⟨6, 0, -2, -1⟩], [⟨6, -1, -1, -1⟩, ⟨7, 0, -1, -1⟩],
    [⟨4, -4, -1, -1⟩, ⟨7, 1, -1, -1⟩], [⟨6, -1, 0, -1⟩, ⟨5, -4, -1, -1⟩],
    [⟨6, 0, -1, -1⟩, ⟨6, -3, 1, -1⟩], [⟨6, 1, -1, -1⟩, ⟨4, -4, 3, -1⟩],
    [⟨6, -1, 0, -1⟩, ⟨4, -1, -3, -1⟩], [⟨6, -1, 0, -1⟩, ⟨6, -2, -1, -1⟩],
    [⟨6, -1, 0, -1⟩, ⟨5, -5, 1, -1⟩], [⟨6, -1, 0, -1⟩, ⟨0, -6, -1, -1⟩],
    [⟨6, -1, 0, -1⟩, ⟨3, -5, -1, -1⟩], [⟨6, -1, 0, -1⟩], [⟨3, -6, 1, -1⟩],
    [⟨0, -7, 1, -1⟩]]
private def candidate5ShortSlice08Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨3, -4, -2, -1⟩], [⟨6, 0, -2, -1⟩],
    [⟨4, -4, 0, -1⟩], [⟨6, 2, -2, -1⟩, ⟨7, 1, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨7, 1, -1, -1⟩],
    [⟨6, 0, -1, -1⟩, ⟨0, -5, -2, -1⟩], [⟨4, -2, -2, -1⟩, ⟨6, -2, -1, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨7, 1, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨7, 1, 0, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨7, 1, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨7, 1, 0, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨7, 1, 0, -1⟩], [⟨4, -4, 0, -1⟩], [⟨6, -2, 1, -1⟩], [⟨4, -4, 0, -1⟩]]
private def candidate5ShortSlice08Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨0, -5, -1, -1⟩], [⟨3, -4, -1, -1⟩],
    [⟨6, 2, -2, -1⟩], [⟨6, 0, -1, -1⟩], [⟨4, -3, -1, -1⟩, ⟨7, 2, -1, -1⟩],
    [⟨5, 0, -2, -1⟩, ⟨5, -3, -1, -1⟩], [⟨6, 1, -1, -1⟩, ⟨5, -4, 1, -1⟩],
    [⟨6, 2, -1, -1⟩, ⟨7, 1, 1, -1⟩], [⟨6, -1, 1, -1⟩], [⟨6, 0, 2, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨0, -6, 1, -1⟩]]
private def candidate5ShortSlice08Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨4, -2, -2, -1⟩],
    [⟨6, 0, -1, -1⟩], [⟨3, -4, 0, -1⟩], [⟨5, 0, -2, -1⟩], [⟨3, -4, 0, -1⟩],
    [⟨3, -4, 0, -1⟩], [⟨3, -4, 0, -1⟩], [⟨3, -4, 0, -1⟩], [⟨3, -4, 0, -1⟩]]
private def candidate5ShortSlice08Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice08Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice08Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice08Band0, candidate5ShortSlice08Band1, candidate5ShortSlice08Band2,
    candidate5ShortSlice08Band3, candidate5ShortSlice08Band4, candidate5ShortSlice08Band5,
    candidate5ShortSlice08Band6, candidate5ShortSlice08Band7, candidate5ShortSlice08Band8,
    candidate5ShortSlice08Band9, candidate5ShortSlice08Band10,
    candidate5ShortSlice08Band11, candidate5ShortSlice08Band12,
    candidate5ShortSlice08Band13, candidate5ShortSlice08Band14,
    candidate5ShortSlice08Band15, candidate5ShortSlice08Band16,
    candidate5ShortSlice08Band17, candidate5ShortSlice08Band18]

private def candidate5ShortSlice08Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice08Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice08_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (8, j, t) (candidate5ShortSlice08Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice08 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (8, j, t) w = true :=
  ⟨_, candidate5ShortSlice08_checked j t⟩

end Freely290
