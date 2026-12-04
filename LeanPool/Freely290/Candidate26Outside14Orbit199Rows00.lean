/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Outside14Orbit199Data

/-! # Candidate 26 outside 14 orbit 199 rows 00

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26Outside14Orbit199Block0 :
    ∀ t : Fin 32, ∀ h : 0 + t.val < 336, candidate26Outside14Orbit199Row ⟨0 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block1 :
    ∀ t : Fin 32,
      ∀ h : 32 + t.val < 336, candidate26Outside14Orbit199Row ⟨32 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block2 :
    ∀ t : Fin 32,
      ∀ h : 64 + t.val < 336, candidate26Outside14Orbit199Row ⟨64 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block3 :
    ∀ t : Fin 32,
      ∀ h : 96 + t.val < 336, candidate26Outside14Orbit199Row ⟨96 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block4 :
    ∀ t : Fin 32,
      ∀ h : 128 + t.val < 336, candidate26Outside14Orbit199Row ⟨128 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block5 :
    ∀ t : Fin 32,
      ∀ h : 160 + t.val < 336, candidate26Outside14Orbit199Row ⟨160 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block6 :
    ∀ t : Fin 32,
      ∀ h : 192 + t.val < 336, candidate26Outside14Orbit199Row ⟨192 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block7 :
    ∀ t : Fin 32,
      ∀ h : 224 + t.val < 336, candidate26Outside14Orbit199Row ⟨224 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block8 :
    ∀ t : Fin 32,
      ∀ h : 256 + t.val < 336, candidate26Outside14Orbit199Row ⟨256 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block9 :
    ∀ t : Fin 32,
      ∀ h : 288 + t.val < 336, candidate26Outside14Orbit199Row ⟨288 + t.val, h⟩ :=
  by decide +kernel

theorem candidate26Outside14Orbit199Block10 :
    ∀ t : Fin 32,
      ∀ h : 320 + t.val < 336, candidate26Outside14Orbit199Row ⟨320 + t.val, h⟩ :=
  by decide +kernel

end Freely290
