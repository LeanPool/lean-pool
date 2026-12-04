/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate9ShortSlice06

/-! # Candidate 9 short slice 07

Finite checks and representation data for escalation candidate 9.
-/


@[expose] public section
namespace Freely290

private def candidate9ShortSlice07Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band5 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨4, -5, 0, -1⟩], [⟨6, -3, -1, -1⟩], [⟨6, -2, -1, -1⟩],
    [⟨4, -5, 0, -1⟩], [⟨4, -5, 0, -1⟩], [⟨4, -5, 0, -1⟩]]
private def candidate9ShortSlice07Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨6, -2, -1, -1⟩], [⟨3, 2, -1, -1⟩], [⟨6, -2, 0, -1⟩],
    [⟨5, 0, -1, -1⟩], [⟨6, -2, 0, -1⟩], [⟨6, -2, 0, -1⟩], [⟨6, -2, 0, -1⟩],
    [⟨6, -2, 0, -1⟩]]
private def candidate9ShortSlice07Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨5, -3, -2, -1⟩], [⟨4, -4, -1, -1⟩], [⟨2, -1, -4, -1⟩],
    [⟨5, -1, -2, -1⟩], [⟨5, 0, -1, -1⟩], [⟨2, -4, -1, -1⟩], [⟨4, 1, -1, -1⟩],
    [⟨6, -2, 1, -1⟩], [⟨5, -1, -1, -1⟩], [⟨4, -5, 2, -1⟩]]
private def candidate9ShortSlice07Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨0, 4, -2, -1⟩], [⟨5, -3, -1, -1⟩], [⟨-2, 4, -2, -1⟩],
    [⟨5, -3, 1, -1⟩], [⟨5, 0, -1, -1⟩], [⟨4, 1, 1, -1⟩], [⟨5, -2, -1, -1⟩],
    [⟨5, -1, -1, -1⟩], [⟨3, 2, 1, -1⟩], [⟨6, -2, 1, -1⟩]]
private def candidate9ShortSlice07Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨4, 2, -2, -1⟩], [⟨0, 4, -3, -1⟩], [⟨5, -1, -2, -1⟩],
    [⟨2, -3, -2, -1⟩], [⟨5, 0, -1, -1⟩],
    [⟨-2, 4, -1, -1⟩, ⟨5, 3, -4, -2⟩, ⟨13, 0, 0, -1⟩, ⟨13, 0, 0, -2⟩, ⟨9, 8, -2, -1⟩,
      ⟨5, -10, -4, -2⟩, ⟨2, 9, -12, -1⟩, ⟨13, -13, 0, -2⟩, ⟨22, -5, -2, -1⟩],
    [⟨5, -1, -1, -1⟩], [⟨5, -3, 2, -1⟩], [⟨4, 1, -1, -1⟩], [⟨4, -4, 1, -1⟩],
    [⟨6, -2, 2, -1⟩]]
private def candidate9ShortSlice07Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨4, 2, -2, -1⟩], [⟨5, -2, -1, -1⟩], [⟨4, -2, -2, -1⟩],
    [⟨5, 0, -1, -1⟩], [⟨5, -1, -1, -1⟩], [⟨5, 0, 1, -1⟩], [⟨2, -3, -1, -1⟩],
    [⟨-1, 4, -1, -1⟩], [⟨5, -3, 1, -1⟩], [⟨3, -4, 1, -1⟩]]
private def candidate9ShortSlice07Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨5, -1, -2, -1⟩], [⟨3, -3, -1, -1⟩], [⟨4, 2, -1, -1⟩],
    [⟨5, 0, -1, -1⟩], [⟨4, 1, -2, -1⟩], [⟨5, 0, 1, -1⟩], [⟨4, -2, -1, -1⟩],
    [⟨3, -1, -2, -1⟩], [⟨0, 4, -1, -1⟩], [⟨5, -3, 2, -1⟩]]
private def candidate9ShortSlice07Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [⟨2, 4, -2, -1⟩], [⟨5, -1, -1, -1⟩], [⟨5, 0, -1, -1⟩],
    [⟨4, 2, -1, -1⟩], [⟨4, 2, 0, -1⟩], [⟨4, 2, 0, -1⟩], [⟨4, 2, 0, -1⟩], [⟨4, 2, 0, -1⟩]]
private def candidate9ShortSlice07Band14 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [⟨5, 0, -1, -1⟩], [⟨2, 4, -1, -1⟩],
    [⟨4, 1, -2, -1⟩], [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩]]
private def candidate9ShortSlice07Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band18 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band19 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice07Band20 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate9ShortSlice07Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate9ShortSlice07Band0, candidate9ShortSlice07Band1, candidate9ShortSlice07Band2,
    candidate9ShortSlice07Band3, candidate9ShortSlice07Band4, candidate9ShortSlice07Band5,
    candidate9ShortSlice07Band6, candidate9ShortSlice07Band7, candidate9ShortSlice07Band8,
    candidate9ShortSlice07Band9, candidate9ShortSlice07Band10,
    candidate9ShortSlice07Band11, candidate9ShortSlice07Band12,
    candidate9ShortSlice07Band13, candidate9ShortSlice07Band14,
    candidate9ShortSlice07Band15, candidate9ShortSlice07Band16,
    candidate9ShortSlice07Band17, candidate9ShortSlice07Band18,
    candidate9ShortSlice07Band19, candidate9ShortSlice07Band20]

private def candidate9ShortSlice07Data (j : Fin 21) (t : Fin 21) :=
  (candidate9ShortSlice07Rows.getD j.val #[]).getD t.val []
private theorem candidate9ShortSlice07_checked :
    ∀ j : Fin 21,
      ∀ t : Fin 21,
        candidate9ShortCheck (7, j, t) (candidate9ShortSlice07Data j t) = true :=
  by decide +kernel

theorem candidate9ShortSlice07 (j : Fin 21) (t : Fin 21) :
    ∃ w, candidate9ShortCheck (7, j, t) w = true :=
  ⟨_, candidate9ShortSlice07_checked j t⟩

end Freely290
