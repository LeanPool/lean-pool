/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate9ShortSlice07

/-! # Candidate 9 short slice 08

Finite checks and representation data for escalation candidate 9.
-/


@[expose] public section
namespace Freely290

private def candidate9ShortSlice08Band0 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band1 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band2 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band3 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band4 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band5 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band6 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨6, -4, -1, -1⟩], [⟨4, 1, 1, -1⟩], [⟨7, -3, 1, -1⟩]]
private def candidate9ShortSlice08Band7 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨6, -4, 0, -1⟩], [⟨1, 3, -1, -1⟩], [⟨3, -4, -2, -1⟩],
    [⟨6, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩], [⟨6, -4, 0, -1⟩]]
private def candidate9ShortSlice08Band8 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨5, 1, -1, -1⟩], [⟨6, -3, -1, -1⟩], [⟨4, -2, -3, -1⟩],
    [⟨6, -1, -1, -1⟩], [⟨6, -2, -1, -1⟩], [⟨5, 0, 2, -1⟩], [⟨3, -4, -1, -1⟩],
    [⟨4, -5, 1, -1⟩]]
private def candidate9ShortSlice08Band9 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨6, -2, -2, -1⟩], [⟨4, -4, -1, -1⟩], [⟨5, 1, -1, -1⟩],
    [⟨6, -1, -1, -1⟩], [⟨5, 0, -2, -1⟩], [⟨6, -1, 1, -1⟩], [⟨5, -3, -1, -1⟩],
    [⟨4, -2, -2, -1⟩], [⟨1, 3, -1, -1⟩], [⟨6, -4, 2, -1⟩]]
private def candidate9ShortSlice08Band10 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [⟨6, -1, -2, -1⟩], [⟨5, 0, -3, -1⟩], [⟨6, -1, -1, -1⟩],
    [⟨5, 1, -1, -1⟩], [⟨5, 0, -2, -1⟩], [⟨6, -1, 0, -1⟩], [⟨6, -1, 0, -1⟩],
    [⟨6, -1, 0, -1⟩], [⟨6, -1, 0, -1⟩], [⟨5, 1, 1, -1⟩]]
private def candidate9ShortSlice08Band11 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨5, 0, -3, -1⟩], [⟨3, 3, -1, -1⟩], [⟨4, 2, -2, -1⟩],
    [⟨5, 1, -1, -1⟩], [⟨4, 2, -1, -1⟩], [⟨5, 1, 0, -1⟩], [⟨5, 1, 0, -1⟩], [⟨5, 1, 0, -1⟩],
    [⟨4, -4, 1, -1⟩], [⟨5, 1, 0, -1⟩]]
private def candidate9ShortSlice08Band12 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [⟨5, -2, -2, -1⟩], [⟨4, -3, -1, -1⟩], [⟨2, 0, -4, -1⟩],
    [⟨5, 0, -2, -1⟩], [⟨5, 1, -1, -1⟩], [⟨2, -3, -1, -1⟩], [⟨4, 2, -1, -1⟩],
    [⟨6, -1, 1, -1⟩], [⟨5, 0, -1, -1⟩], [⟨4, -4, 2, -1⟩]]
private def candidate9ShortSlice08Band13 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [⟨3, -3, -1, -1⟩], [⟨5, -2, -1, -1⟩], [⟨5, 0, -2, -1⟩],
    [⟨4, 2, -2, -1⟩], [⟨5, 1, -1, -1⟩], [⟨2, 0, -3, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨5, 0, -1, -1⟩]]
private def candidate9ShortSlice08Band14 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [⟨5, -2, 0, -1⟩], [⟨0, 5, -1, -1⟩], [⟨2, -2, -2, -1⟩],
    [⟨5, -2, 0, -1⟩], [⟨5, -2, 0, -1⟩], [⟨5, -2, 0, -1⟩], [⟨5, -2, 0, -1⟩]]
private def candidate9ShortSlice08Band15 : Array (List CompactQuaternaryVector) :=
  #[[], [], [], [], [], [], [], [], [], [], [⟨4, 3, -1, -1⟩], [⟨5, -1, -1, -1⟩],
    [⟨5, -2, 1, -1⟩]]
private def candidate9ShortSlice08Band16 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band17 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band18 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band19 : Array (List CompactQuaternaryVector) :=
  #[]
private def candidate9ShortSlice08Band20 : Array (List CompactQuaternaryVector) :=
  #[]

private def candidate9ShortSlice08Rows : Array (Array (List CompactQuaternaryVector)) :=
  #[candidate9ShortSlice08Band0, candidate9ShortSlice08Band1, candidate9ShortSlice08Band2,
    candidate9ShortSlice08Band3, candidate9ShortSlice08Band4, candidate9ShortSlice08Band5,
    candidate9ShortSlice08Band6, candidate9ShortSlice08Band7, candidate9ShortSlice08Band8,
    candidate9ShortSlice08Band9, candidate9ShortSlice08Band10,
    candidate9ShortSlice08Band11, candidate9ShortSlice08Band12,
    candidate9ShortSlice08Band13, candidate9ShortSlice08Band14,
    candidate9ShortSlice08Band15, candidate9ShortSlice08Band16,
    candidate9ShortSlice08Band17, candidate9ShortSlice08Band18,
    candidate9ShortSlice08Band19, candidate9ShortSlice08Band20]

private def candidate9ShortSlice08Data (j : Fin 21) (t : Fin 21) :=
  (candidate9ShortSlice08Rows.getD j.val #[]).getD t.val []
private theorem candidate9ShortSlice08_checked :
    ∀ j : Fin 21,
      ∀ t : Fin 21,
        candidate9ShortCheck (8, j, t) (candidate9ShortSlice08Data j t) = true :=
  by decide +kernel

theorem candidate9ShortSlice08 (j : Fin 21) (t : Fin 21) :
    ∃ w, candidate9ShortCheck (8, j, t) w = true :=
  ⟨_, candidate9ShortSlice08_checked j t⟩

end Freely290
