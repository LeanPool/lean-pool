/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate5ShortSlice09

/-! # Candidate 5 short slice 10

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

private def candidate5ShortSlice10Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨5, -6, -2, -1⟩], [⟨7, -4, -1, -1⟩],
    [⟨4, -8, 0, -1⟩], [⟨6, -4, -2, -1⟩], [⟨4, -8, 0, -1⟩], [⟨4, -8, 0, -1⟩],
    [⟨4, -8, 0, -1⟩], [⟨4, -8, 0, -1⟩], [⟨4, -8, 0, -1⟩]]
private def candidate5ShortSlice10Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨1, -8, -1, -1⟩], [⟨4, -7, -1, -1⟩],
    [⟨7, -1, -2, -1⟩], [⟨7, -3, -1, -1⟩], [⟨5, -6, -1, -1⟩, ⟨8, -1, -1, -1⟩],
    [⟨6, -3, -2, -1⟩, ⟨6, -6, -1, -1⟩], [⟨7, -2, -1, -1⟩, ⟨6, -7, 1, -1⟩],
    [⟨7, -1, -1, -1⟩, ⟨8, -2, 1, -1⟩], [⟨7, -4, 1, -1⟩], [⟨7, -3, 2, -1⟩],
    [⟨6, -4, -1, -1⟩], [⟨1, -9, 1, -1⟩]]
private def candidate5ShortSlice10Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨4, -6, -2, -1⟩], [⟨7, -2, -2, -1⟩],
    [⟨5, -6, 0, -1⟩], [⟨7, 0, -2, -1⟩, ⟨8, -1, 0, -1⟩], [⟨5, -6, 0, -1⟩, ⟨8, -1, -1, -1⟩],
    [⟨7, -2, -1, -1⟩, ⟨1, -7, -2, -1⟩], [⟨5, -4, -2, -1⟩, ⟨7, -4, -1, -1⟩],
    [⟨5, -6, 0, -1⟩, ⟨8, -1, 0, -1⟩], [⟨5, -6, 0, -1⟩, ⟨8, -1, 0, -1⟩],
    [⟨5, -6, 0, -1⟩, ⟨8, -1, 0, -1⟩], [⟨5, -6, 0, -1⟩, ⟨8, -1, 0, -1⟩],
    [⟨5, -6, 0, -1⟩, ⟨8, -1, 0, -1⟩], [⟨5, -6, 0, -1⟩], [⟨7, -4, 1, -1⟩],
    [⟨5, -6, 0, -1⟩]]
private def candidate5ShortSlice10Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨7, -2, -2, -1⟩], [⟨6, -2, -3, -1⟩],
    [⟨7, -1, -2, -1⟩], [⟨7, -2, -1, -1⟩, ⟨8, -1, -1, -1⟩],
    [⟨5, -5, -1, -1⟩, ⟨8, 0, -1, -1⟩], [⟨7, -2, 0, -1⟩, ⟨6, -5, -1, -1⟩],
    [⟨7, -1, -1, -1⟩, ⟨7, -4, 1, -1⟩], [⟨7, 0, -1, -1⟩, ⟨5, -5, 3, -1⟩],
    [⟨7, -2, 0, -1⟩, ⟨5, -2, -3, -1⟩], [⟨7, -2, 0, -1⟩, ⟨7, -3, -1, -1⟩],
    [⟨7, -2, 0, -1⟩, ⟨6, -6, 1, -1⟩], [⟨7, -2, 0, -1⟩, ⟨1, -7, -1, -1⟩],
    [⟨7, -2, 0, -1⟩, ⟨4, -6, -1, -1⟩], [⟨7, -2, 0, -1⟩], [⟨4, -7, 1, -1⟩],
    [⟨1, -8, 1, -1⟩]]
private def candidate5ShortSlice10Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨5, -3, -3, -1⟩], [⟨5, -4, -2, -1⟩],
    [⟨7, 0, -2, -1⟩, ⟨6, -5, 0, -1⟩], [⟨4, 0, -4, -1⟩, ⟨8, 0, -1, -1⟩],
    [⟨7, -1, -1, -1⟩, ⟨6, -5, 0, -1⟩], [⟨4, -4, -2, -1⟩, ⟨7, -3, -1, -1⟩],
    [⟨7, 0, -1, -1⟩, ⟨7, -1, -2, -1⟩], [⟨1, 2, -4, -1⟩, ⟨6, -5, 0, -1⟩],
    [⟨5, -4, -1, -1⟩, ⟨6, -5, 0, -1⟩], [⟨5, -2, -2, -1⟩, ⟨6, -5, 0, -1⟩],
    [⟨7, -2, 1, -1⟩, ⟨6, -5, 0, -1⟩], [⟨1, -4, -2, -1⟩, ⟨6, -5, 0, -1⟩],
    [⟨6, -2, -1, -1⟩, ⟨6, -5, 0, -1⟩], [⟨5, -6, 2, -1⟩], [⟨7, -3, 1, -1⟩]]
private def candidate5ShortSlice10Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨7, -1, -2, -1⟩], [⟨6, -1, -3, -1⟩],
    [⟨7, 0, -2, -1⟩], [⟨7, -1, -1, -1⟩, ⟨8, 0, -1, -1⟩],
    [⟨5, -4, -1, -1⟩, ⟨8, 1, -1, -1⟩], [⟨7, -1, 0, -1⟩, ⟨6, -4, -1, -1⟩],
    [⟨7, 0, -1, -1⟩, ⟨7, -3, 1, -1⟩], [⟨7, 1, -1, -1⟩, ⟨5, -4, 3, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨5, -1, -3, -1⟩], [⟨7, -1, 0, -1⟩, ⟨7, -2, -1, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨6, -5, 1, -1⟩], [⟨7, -1, 0, -1⟩, ⟨1, -6, -1, -1⟩],
    [⟨7, -1, 0, -1⟩, ⟨4, -5, -1, -1⟩], [⟨7, -1, 0, -1⟩], [⟨4, -6, 1, -1⟩],
    [⟨1, -7, 1, -1⟩]]
private def candidate5ShortSlice10Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨4, -4, -2, -1⟩], [⟨7, 0, -2, -1⟩],
    [⟨5, -4, 0, -1⟩], [⟨7, 2, -2, -1⟩, ⟨8, 1, 0, -1⟩], [⟨5, -4, 0, -1⟩, ⟨8, 1, -1, -1⟩],
    [⟨7, 0, -1, -1⟩, ⟨1, -5, -2, -1⟩], [⟨5, -2, -2, -1⟩, ⟨7, -2, -1, -1⟩],
    [⟨5, -4, 0, -1⟩, ⟨8, 1, 0, -1⟩], [⟨5, -4, 0, -1⟩, ⟨8, 1, 0, -1⟩],
    [⟨5, -4, 0, -1⟩, ⟨8, 1, 0, -1⟩], [⟨5, -4, 0, -1⟩, ⟨8, 1, 0, -1⟩],
    [⟨5, -4, 0, -1⟩, ⟨8, 1, 0, -1⟩], [⟨5, -4, 0, -1⟩], [⟨7, -2, 1, -1⟩], [⟨5, -4, 0, -1⟩]]
private def candidate5ShortSlice10Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [⟨1, -5, -1, -1⟩], [⟨4, -4, -1, -1⟩],
    [⟨7, 2, -2, -1⟩], [⟨7, 0, -1, -1⟩], [⟨5, -3, -1, -1⟩, ⟨8, 2, -1, -1⟩],
    [⟨6, 0, -2, -1⟩, ⟨6, -3, -1, -1⟩], [⟨7, 1, -1, -1⟩, ⟨6, -4, 1, -1⟩],
    [⟨7, 2, -1, -1⟩, ⟨8, 1, 1, -1⟩], [⟨7, -1, 1, -1⟩], [⟨7, 0, 2, -1⟩], [⟨6, -1, -1, -1⟩],
    [⟨1, -6, 1, -1⟩]]
private def candidate5ShortSlice10Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [⟨5, -2, -2, -1⟩],
    [⟨7, 0, -1, -1⟩], [⟨4, -4, 0, -1⟩], [⟨6, 0, -2, -1⟩], [⟨4, -4, 0, -1⟩],
    [⟨4, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩], [⟨4, -4, 0, -1⟩]]
private def candidate5ShortSlice10Band14 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate5ShortSlice10Band18 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate5ShortSlice10Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate5ShortSlice10Band0, candidate5ShortSlice10Band1, candidate5ShortSlice10Band2,
    candidate5ShortSlice10Band3, candidate5ShortSlice10Band4, candidate5ShortSlice10Band5,
    candidate5ShortSlice10Band6, candidate5ShortSlice10Band7, candidate5ShortSlice10Band8,
    candidate5ShortSlice10Band9, candidate5ShortSlice10Band10,
    candidate5ShortSlice10Band11, candidate5ShortSlice10Band12,
    candidate5ShortSlice10Band13, candidate5ShortSlice10Band14,
    candidate5ShortSlice10Band15, candidate5ShortSlice10Band16,
    candidate5ShortSlice10Band17, candidate5ShortSlice10Band18]

private def candidate5ShortSlice10Data (j : Fin 19) (t : Fin 33) :=
  (candidate5ShortSlice10Rows.getD j.val #[]).getD t.val []
private theorem candidate5ShortSlice10_checked :
    ∀ j : Fin 19,
      ∀ t : Fin 33,
        candidate5ShortCheck (10, j, t) (candidate5ShortSlice10Data j t) = true :=
  by decide +kernel

theorem candidate5ShortSlice10 (j : Fin 19) (t : Fin 33) :
    ∃ w, candidate5ShortCheck (10, j, t) w = true :=
  ⟨_, candidate5ShortSlice10_checked j t⟩

end Freely290
