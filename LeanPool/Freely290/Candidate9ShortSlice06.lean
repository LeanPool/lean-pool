/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate9ShortSlice05

/-! # Candidate 9 short slice 06

Finite checks and representation data for escalation candidate 9.
-/


@[expose] public section
namespace Freely290

private def candidate9ShortSlice06Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band5 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨5, -4, -1, -1⟩], [⟨3, 1, 1, -1⟩], [⟨6, -3, 1, -1⟩]]
private def candidate9ShortSlice06Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨5, -4, 0, -1⟩], [⟨0, 3, -1, -1⟩], [⟨2, -4, -2, -1⟩],
    [⟨5, -4, 0, -1⟩], [⟨5, -4, 0, -1⟩], [⟨5, -4, 0, -1⟩], [⟨5, -4, 0, -1⟩]]
private def candidate9ShortSlice06Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨4, 1, -1, -1⟩], [⟨5, -3, -1, -1⟩], [⟨3, -2, -3, -1⟩],
    [⟨5, -1, -1, -1⟩], [⟨5, -2, -1, -1⟩], [⟨4, 0, 2, -1⟩], [⟨2, -4, -1, -1⟩],
    [⟨3, -5, 1, -1⟩]]
private def candidate9ShortSlice06Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨5, -2, -2, -1⟩], [⟨3, -4, -1, -1⟩], [⟨4, 1, -1, -1⟩],
    [⟨5, -1, -1, -1⟩], [⟨4, 0, -2, -1⟩], [⟨5, -1, 1, -1⟩], [⟨4, -3, -1, -1⟩],
    [⟨3, -2, -2, -1⟩], [⟨0, 3, -1, -1⟩], [⟨5, -4, 2, -1⟩]]
private def candidate9ShortSlice06Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨5, -1, -2, -1⟩], [⟨4, 0, -3, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨4, 1, -1, -1⟩], [⟨4, 0, -2, -1⟩], [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩],
    [⟨5, -1, 0, -1⟩], [⟨5, -1, 0, -1⟩], [⟨4, 1, 1, -1⟩]]
private def candidate9ShortSlice06Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨4, 0, -3, -1⟩], [⟨2, 3, -1, -1⟩], [⟨3, 2, -2, -1⟩],
    [⟨4, 1, -1, -1⟩], [⟨3, 2, -1, -1⟩], [⟨4, 1, 0, -1⟩], [⟨4, 1, 0, -1⟩], [⟨4, 1, 0, -1⟩],
    [⟨3, -4, 1, -1⟩], [⟨4, 1, 0, -1⟩]]
private def candidate9ShortSlice06Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨4, -2, -2, -1⟩], [⟨3, -3, -1, -1⟩], [⟨1, 0, -4, -1⟩],
    [⟨4, 0, -2, -1⟩], [⟨4, 1, -1, -1⟩], [⟨1, -3, -1, -1⟩], [⟨3, 2, -1, -1⟩],
    [⟨5, -1, 1, -1⟩], [⟨4, 0, -1, -1⟩], [⟨3, -4, 2, -1⟩]]
private def candidate9ShortSlice06Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [⟨2, -3, -1, -1⟩], [⟨4, -2, -1, -1⟩], [⟨4, 0, -2, -1⟩],
    [⟨3, 2, -2, -1⟩], [⟨4, 1, -1, -1⟩], [⟨1, 0, -3, -1⟩], [⟨4, -1, -1, -1⟩],
    [⟨4, 0, -1, -1⟩]]
private def candidate9ShortSlice06Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨4, -2, 0, -1⟩], [⟨-1, 5, -1, -1⟩],
    [⟨1, -2, -2, -1⟩], [⟨4, -2, 0, -1⟩], [⟨4, -2, 0, -1⟩], [⟨4, -2, 0, -1⟩],
    [⟨4, -2, 0, -1⟩]]
private def candidate9ShortSlice06Band14 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨3, 3, -1, -1⟩], [⟨4, -1, -1, -1⟩],
    [⟨4, -2, 1, -1⟩]]
private def candidate9ShortSlice06Band15 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band18 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band19 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice06Band20 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate9ShortSlice06Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate9ShortSlice06Band0, candidate9ShortSlice06Band1, candidate9ShortSlice06Band2,
    candidate9ShortSlice06Band3, candidate9ShortSlice06Band4, candidate9ShortSlice06Band5,
    candidate9ShortSlice06Band6, candidate9ShortSlice06Band7, candidate9ShortSlice06Band8,
    candidate9ShortSlice06Band9, candidate9ShortSlice06Band10,
    candidate9ShortSlice06Band11, candidate9ShortSlice06Band12,
    candidate9ShortSlice06Band13, candidate9ShortSlice06Band14,
    candidate9ShortSlice06Band15, candidate9ShortSlice06Band16,
    candidate9ShortSlice06Band17, candidate9ShortSlice06Band18,
    candidate9ShortSlice06Band19, candidate9ShortSlice06Band20]

private def candidate9ShortSlice06Data (j : Fin 21) (t : Fin 21) :=
  (candidate9ShortSlice06Rows.getD j.val #[]).getD t.val []
private theorem candidate9ShortSlice06_checked :
    ∀ j : Fin 21,
      ∀ t : Fin 21,
        candidate9ShortCheck (6, j, t) (candidate9ShortSlice06Data j t) = true :=
  by decide +kernel

theorem candidate9ShortSlice06 (j : Fin 21) (t : Fin 21) :
    ∃ w, candidate9ShortCheck (6, j, t) w = true :=
  ⟨_, candidate9ShortSlice06_checked j t⟩

end Freely290
