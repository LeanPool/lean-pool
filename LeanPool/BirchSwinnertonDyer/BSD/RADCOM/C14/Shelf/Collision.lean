/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Crash.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Back.Local
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.BoardExist
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.Return
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.Play
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.Row
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Back.LocalKit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Crash.Impact
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Thermal.Packing

/-! Shelf collision from the abstract crash. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
namespace Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)

open Finset OAI.NumberTheory.ShaFiniteness.Edge

variable [W.TensorCompat] [Nonempty ι] [Nonempty κ] {b} {η : ℝ}

theorem pass (pos : 0 < η) (sm : b.Small η) {c d : Load} {y : F M}
    (q : (b.broker c).Quote (b.tag c) y) (sub : d.Sub c) :
    b.arena.Pass p η d y := by
  have Q := (b.broker c).tariff
  have qr : (b.broker c).Quote (b.root c d) (b.arena.root d y) :=
    b.quote_root q _
  constructor
  · intro i
    refine (Q.dist_sq_le qr (b.quote_hit qr d.s i)).trans ?_
    exact expect_le univ_nonempty fun r _ =>
      (sm.tests r sub (le_refl 0) (by intro; rw [zero_mul]; exact fun _ => pos.le)).motion i
  · intro a ha hw hv
    have qe (i) : (b.broker c).Quote (fun r => b.endpt c d r i) (b.arena.endpoint d y i) :=
      b.quote_hit q _ _
    obtain ⟨z, qz⟩ := Q.sup' univ_nonempty (fun i _ => qe i)
    refine (Q.bnd qr qz ha (fun r => (sm.tests r sub ha.le hw).bound hv)).mono_right ?_
    apply dil_mono
    exact sup'_le _ _ fun i hi => Q.mono (qe i) qz (fun r => le_sup' (b.endpt c d r) hi)

theorem seed (pos : 0 < η) (sm : b.Small η) : b.arena.Seed p η := by
  intro c _
  obtain ⟨y, q, m, cap, supp⟩ := b.exists_play c
  obtain ⟨z, qz, away⟩ := b.exists_baseline c
  refine ⟨y, z, ⟨m, cap, supp, b.play_ok q, fun _ sub _ => pass pos sm q sub⟩,
    away, ((b.broker c).tariff.dist_sq_le q qz).trans ?_⟩
  exact expect_le univ_nonempty (fun r _ => b.tag_dist r c)

end Shelf.Board

open Sheet

public instance shelf_collision :
    Shelf where
  collision n l win torch := by
    obtain ⟨_, _, ⟨b⟩⟩ := Shelf.exists_board n l win torch
    obtain ⟨_, pos, sm⟩ := b.exists_small
    exact b.collision_of_seed pos (Shelf.Board.seed pos sm)

end OAI.NumberTheory.BSD.RADCOM.C14
