/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice10

/-! # Candidate 5 short slice 11

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice11Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨7, -5, -1, -1⟩], [⟨7, -3, -2, -1⟩],
    [⟨8, -2, 0, -1⟩], [⟨8, -2, 0, -1⟩], [⟨8, -2, 0, -1⟩]]
private def candidate5ShortSlice11Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨8, -1, -1, -1⟩], [⟨2, -7, -2, -1⟩],
    [⟨2, -3, -4, -1⟩], [⟨4, -6, -2, -1⟩], [⟨7, -4, -1, -1⟩], [⟨7, -5, 1, -1⟩],
    [⟨4, -8, 2, -1⟩], [⟨6, -3, -2, -1⟩], [⟨6, -5, -1, -1⟩], [⟨7, -3, -1, -1⟩]]
private def candidate5ShortSlice11Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨4, -5, -3, -1⟩], [⟨7, -4, -1, -1⟩],
    [⟨4, -7, 1, -1⟩], [⟨5, -6, -1, -1⟩, ⟨2, -8, -1, -1⟩],
    [⟨6, -5, -1, -1⟩, ⟨7, -5, -1, -1⟩], [⟨7, -1, -2, -1⟩, ⟨8, -3, -1, -1⟩],
    [⟨2, -7, -1, -1⟩, ⟨4, -1, -4, -1⟩], [⟨7, -3, -1, -1⟩, ⟨8, -4, 1, -1⟩],
    [⟨6, -6, 1, -1⟩, ⟨7, -6, 1, -1⟩], [⟨5, -7, 1, -1⟩, ⟨8, -2, -1, -1⟩],
    [⟨4, -6, -1, -1⟩], [⟨7, -2, -1, -1⟩], [⟨8, -2, 1, -1⟩]]
private def candidate5ShortSlice11Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨7, -1, -3, -1⟩], [⟨6, -4, -2, -1⟩],
    [⟨2, -6, -2, -1⟩], [⟨6, -5, 0, -1⟩, ⟨7, -5, 0, -1⟩],
    [⟨7, -3, -1, -1⟩, ⟨7, -5, 0, -1⟩], [⟨6, -3, -2, -1⟩, ⟨7, -3, -2, -1⟩],
    [⟨6, -5, 0, -1⟩, ⟨5, -5, -2, -1⟩], [⟨6, -5, 0, -1⟩, ⟨7, -5, 0, -1⟩],
    [⟨6, -5, 0, -1⟩, ⟨7, -5, 0, -1⟩], [⟨6, -5, 0, -1⟩, ⟨7, -5, 0, -1⟩],
    [⟨6, -5, 0, -1⟩, ⟨7, -5, 0, -1⟩], [⟨6, -5, 0, -1⟩], [⟨6, -5, 0, -1⟩],
    [⟨8, -1, 1, -1⟩]]
private def candidate5ShortSlice11Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨8, 0, -1, -1⟩], [⟨7, 0, -3, -1⟩],
    [⟨7, -3, 0, -1⟩], [⟨5, -5, -1, -1⟩, ⟨2, -7, -1, -1⟩],
    [⟨6, -4, -1, -1⟩, ⟨7, -4, -1, -1⟩], [⟨7, -3, 0, -1⟩, ⟨8, -2, -1, -1⟩],
    [⟨2, -6, -1, -1⟩, ⟨3, -4, -3, -1⟩], [⟨7, -3, 0, -1⟩, ⟨7, -2, -2, -1⟩],
    [⟨7, -3, 0, -1⟩, ⟨5, -2, -3, -1⟩], [⟨7, -3, 0, -1⟩, ⟨8, -1, -1, -1⟩],
    [⟨7, -3, 0, -1⟩, ⟨7, -5, 1, -1⟩], [⟨7, -3, 0, -1⟩, ⟨8, 0, -1, -1⟩], [⟨7, -3, 0, -1⟩],
    [⟨7, -4, 1, -1⟩], [⟨8, -1, 1, -1⟩]]
private def candidate5ShortSlice11Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨7, 0, -3, -1⟩], [⟨6, -3, -2, -1⟩],
    [⟨2, -5, -2, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -4, 0, -1⟩],
    [⟨7, -2, -1, -1⟩, ⟨7, -4, 0, -1⟩], [⟨6, -2, -2, -1⟩, ⟨7, -2, -2, -1⟩],
    [⟨6, -4, 0, -1⟩, ⟨5, -4, -2, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -4, 0, -1⟩],
    [⟨6, -4, 0, -1⟩, ⟨7, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩, ⟨7, -4, 0, -1⟩],
    [⟨6, -4, 0, -1⟩, ⟨7, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩], [⟨8, 0, 1, -1⟩]]
private def candidate5ShortSlice11Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [⟨4, -3, -3, -1⟩], [⟨7, -2, -1, -1⟩],
    [⟨4, -5, 1, -1⟩], [⟨5, -4, -1, -1⟩, ⟨2, -6, -1, -1⟩],
    [⟨6, -3, -1, -1⟩, ⟨7, -3, -1, -1⟩], [⟨7, 1, -2, -1⟩, ⟨8, -1, -1, -1⟩],
    [⟨2, -5, -1, -1⟩, ⟨4, 1, -4, -1⟩], [⟨7, -1, -1, -1⟩, ⟨8, -2, 1, -1⟩],
    [⟨6, -4, 1, -1⟩, ⟨7, -4, 1, -1⟩], [⟨5, -5, 1, -1⟩, ⟨8, 0, -1, -1⟩], [⟨4, -4, -1, -1⟩],
    [⟨7, 0, -1, -1⟩], [⟨8, 0, 1, -1⟩]]
private def candidate5ShortSlice11Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [⟨8, 2, -1, -1⟩],
    [⟨2, -4, -2, -1⟩], [⟨2, 0, -4, -1⟩], [⟨4, -3, -2, -1⟩], [⟨7, -1, -1, -1⟩],
    [⟨7, -2, 1, -1⟩], [⟨4, -5, 2, -1⟩], [⟨6, 0, -2, -1⟩], [⟨6, -2, -1, -1⟩],
    [⟨7, 0, -1, -1⟩]]
private def candidate5ShortSlice11Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨7, -1, -1, -1⟩],
    [⟨7, 1, -2, -1⟩], [⟨8, 2, 0, -1⟩], [⟨8, 2, 0, -1⟩], [⟨8, 2, 0, -1⟩]]
private def candidate5ShortSlice11Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice11Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice11Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice11Band0, candidate5ShortSlice11Band1, candidate5ShortSlice11Band2,
    candidate5ShortSlice11Band3, candidate5ShortSlice11Band4, candidate5ShortSlice11Band5,
    candidate5ShortSlice11Band6, candidate5ShortSlice11Band7, candidate5ShortSlice11Band8,
    candidate5ShortSlice11Band9, candidate5ShortSlice11Band10,
    candidate5ShortSlice11Band11, candidate5ShortSlice11Band12,
    candidate5ShortSlice11Band13, candidate5ShortSlice11Band14,
    candidate5ShortSlice11Band15, candidate5ShortSlice11Band16,
    candidate5ShortSlice11Band17, candidate5ShortSlice11Band18]

private def candidate5ShortSlice11Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice11Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice11_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (11, j, t) (candidate5ShortSlice11Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice11 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (11, j, t) w = true :=
  ⟨_, candidate5ShortSlice11_checked j t⟩

end Freely290
