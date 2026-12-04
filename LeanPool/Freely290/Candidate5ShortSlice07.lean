/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice06

/-! # Candidate 5 short slice 07

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice07Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨5, -5, -1, -1⟩], [⟨5, -3, -2, -1⟩],
    [⟨6, -2, 0, -1⟩], [⟨6, -2, 0, -1⟩], [⟨6, -2, 0, -1⟩]]
private def candidate5ShortSlice07Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨6, -1, -1, -1⟩], [⟨0, -7, -2, -1⟩],
    [⟨0, -3, -4, -1⟩], [⟨2, -6, -2, -1⟩], [⟨5, -4, -1, -1⟩], [⟨5, -5, 1, -1⟩],
    [⟨2, -8, 2, -1⟩], [⟨4, -3, -2, -1⟩], [⟨4, -5, -1, -1⟩], [⟨5, -3, -1, -1⟩]]
private def candidate5ShortSlice07Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨2, -5, -3, -1⟩], [⟨5, -4, -1, -1⟩],
    [⟨2, -7, 1, -1⟩], [⟨3, -6, -1, -1⟩, ⟨0, -8, -1, -1⟩],
    [⟨4, -5, -1, -1⟩, ⟨5, -5, -1, -1⟩], [⟨5, -1, -2, -1⟩, ⟨6, -3, -1, -1⟩],
    [⟨0, -7, -1, -1⟩, ⟨2, -1, -4, -1⟩], [⟨5, -3, -1, -1⟩, ⟨6, -4, 1, -1⟩],
    [⟨4, -6, 1, -1⟩, ⟨5, -6, 1, -1⟩], [⟨3, -7, 1, -1⟩, ⟨6, -2, -1, -1⟩],
    [⟨2, -6, -1, -1⟩], [⟨5, -2, -1, -1⟩], [⟨6, -2, 1, -1⟩]]
private def candidate5ShortSlice07Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨5, -1, -3, -1⟩], [⟨4, -4, -2, -1⟩],
    [⟨0, -6, -2, -1⟩], [⟨4, -5, 0, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨5, -3, -1, -1⟩, ⟨5, -5, 0, -1⟩], [⟨4, -3, -2, -1⟩, ⟨5, -3, -2, -1⟩],
    [⟨4, -5, 0, -1⟩, ⟨3, -5, -2, -1⟩], [⟨4, -5, 0, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨4, -5, 0, -1⟩, ⟨5, -5, 0, -1⟩], [⟨4, -5, 0, -1⟩, ⟨5, -5, 0, -1⟩],
    [⟨4, -5, 0, -1⟩, ⟨5, -5, 0, -1⟩], [⟨4, -5, 0, -1⟩], [⟨4, -5, 0, -1⟩],
    [⟨6, -1, 1, -1⟩]]
private def candidate5ShortSlice07Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨6, 0, -1, -1⟩], [⟨5, 0, -3, -1⟩],
    [⟨5, -3, 0, -1⟩], [⟨3, -5, -1, -1⟩, ⟨0, -7, -1, -1⟩],
    [⟨4, -4, -1, -1⟩, ⟨5, -4, -1, -1⟩], [⟨5, -3, 0, -1⟩, ⟨6, -2, -1, -1⟩],
    [⟨0, -6, -1, -1⟩, ⟨1, -4, -3, -1⟩], [⟨5, -3, 0, -1⟩, ⟨5, -2, -2, -1⟩],
    [⟨5, -3, 0, -1⟩, ⟨3, -2, -3, -1⟩], [⟨5, -3, 0, -1⟩, ⟨6, -1, -1, -1⟩],
    [⟨5, -3, 0, -1⟩, ⟨5, -5, 1, -1⟩], [⟨5, -3, 0, -1⟩, ⟨6, 0, -1, -1⟩], [⟨5, -3, 0, -1⟩],
    [⟨5, -4, 1, -1⟩], [⟨6, -1, 1, -1⟩]]
private def candidate5ShortSlice07Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨5, 0, -3, -1⟩], [⟨4, -3, -2, -1⟩],
    [⟨0, -5, -2, -1⟩], [⟨4, -4, 0, -1⟩, ⟨5, -4, 0, -1⟩],
    [⟨5, -2, -1, -1⟩, ⟨5, -4, 0, -1⟩], [⟨4, -2, -2, -1⟩, ⟨5, -2, -2, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨3, -4, -2, -1⟩], [⟨4, -4, 0, -1⟩, ⟨5, -4, 0, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨5, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩, ⟨5, -4, 0, -1⟩],
    [⟨4, -4, 0, -1⟩, ⟨5, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩], [⟨6, 0, 1, -1⟩]]
private def candidate5ShortSlice07Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨2, -3, -3, -1⟩], [⟨5, -2, -1, -1⟩],
    [⟨2, -5, 1, -1⟩], [⟨3, -4, -1, -1⟩, ⟨0, -6, -1, -1⟩],
    [⟨4, -3, -1, -1⟩, ⟨5, -3, -1, -1⟩], [⟨5, 1, -2, -1⟩, ⟨6, -1, -1, -1⟩],
    [⟨0, -5, -1, -1⟩, ⟨2, 1, -4, -1⟩], [⟨5, -1, -1, -1⟩, ⟨6, -2, 1, -1⟩],
    [⟨4, -4, 1, -1⟩, ⟨5, -4, 1, -1⟩], [⟨3, -5, 1, -1⟩, ⟨6, 0, -1, -1⟩], [⟨2, -4, -1, -1⟩],
    [⟨5, 0, -1, -1⟩], [⟨6, 0, 1, -1⟩]]
private def candidate5ShortSlice07Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [⟨6, 2, -1, -1⟩],
    [⟨0, -4, -2, -1⟩], [⟨0, 0, -4, -1⟩], [⟨2, -3, -2, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨5, -2, 1, -1⟩], [⟨2, -5, 2, -1⟩], [⟨4, 0, -2, -1⟩], [⟨4, -2, -1, -1⟩],
    [⟨5, 0, -1, -1⟩]]
private def candidate5ShortSlice07Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨5, -1, -1, -1⟩],
    [⟨5, 1, -2, -1⟩], [⟨6, 2, 0, -1⟩], [⟨6, 2, 0, -1⟩], [⟨6, 2, 0, -1⟩]]
private def candidate5ShortSlice07Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice07Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice07Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice07Band0, candidate5ShortSlice07Band1, candidate5ShortSlice07Band2,
    candidate5ShortSlice07Band3, candidate5ShortSlice07Band4, candidate5ShortSlice07Band5,
    candidate5ShortSlice07Band6, candidate5ShortSlice07Band7, candidate5ShortSlice07Band8,
    candidate5ShortSlice07Band9, candidate5ShortSlice07Band10,
    candidate5ShortSlice07Band11, candidate5ShortSlice07Band12,
    candidate5ShortSlice07Band13, candidate5ShortSlice07Band14,
    candidate5ShortSlice07Band15, candidate5ShortSlice07Band16,
    candidate5ShortSlice07Band17, candidate5ShortSlice07Band18]

private def candidate5ShortSlice07Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice07Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice07_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (7, j, t) (candidate5ShortSlice07Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice07 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (7, j, t) w = true :=
  ⟨_, candidate5ShortSlice07_checked j t⟩

end Freely290
