/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Live

/-! # Blank messages and seed owners -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

/-- The message with empty parent board, guard `g` and no request. -/
@[internal] def blank (g : Guard s) : Message s := ★(⟨∅,g,none⟩)
/-- The owner born at time `0` from the blank message of `g`. -/
@[internal] def seed (g : Guard s) : Owner s := (blank g).birth 0

/-- Generic solution socket. Owner has no parents; job just the plugged guard. -/
@[internal] def sample (g : Guard s) : Socket s := (seed g).socket

theorem seed_parents (g : Guard s) : (seed g).parents = ⊥ := by
  rw [seed,Owner.parents_birth]; standardize; rfl

theorem seed_job (g : Guard s) : (seed g).job = plug (sample g) ▷ g := by
  rw [seed,Owner.job_birth]; standardize; rfl

namespace Market
variable (M o)

theorem valid_seed (hg : B.Ok g) : M.Valid o {seed g} := by
  have c : (seed g).cluster = {seed g} := by simp [Owner.cluster,seed_parents]
  rw [← c]
  apply Valid.extend (by rw [seed_parents]; exact .bot)
  have place : (seed g).job.On (seed g).area := by
    rw [seed_job]; exact (g.onPlug _).mono (seed g).socket_in
  refine ⟨by rw [seed_parents]; exact Board.closed_bot,by simp [seed_parents],
    by rw [seed_job]; exact hg.inPlug _,by rw [c]; exact place,?_⟩
  rw [Owner.localJob,place.cut_eq,seed_parents,Board.jobs_bot]
  simp only [delta,bot_sup_eq,M.cost_empty,sub_zero,sub_self]
  rtrop

theorem ready_sample (hg : B.Ok g) : M.Ready o (sample g) :=
  ⟨_,M.valid_seed o hg,(seed g).socket_in⟩

theorem exists_ready : ∃ f, M.Ready o f := ⟨_,M.ready_sample o B.ok_bot⟩

theorem silent_sample (hg : B.Ok g) : M.Silent o (plug (sample g) ▷ g) :=
  ⟨_,M.valid_seed o hg,.of_le (M.valid_seed o hg).ok (by rw [Board.jobs_only,seed_job])⟩

theorem sample_iff (hg : B.Ok g) (hh : B.Ok h) :
    M.Silent o (plug (sample g) ▷ h) ↔ M.Knows o g h := by
  refine ⟨fun p => ⟨hg,hh,?_⟩,fun p => (M.silent_sample o hg).trans (p.inPlug _)⟩
  have e := (p.knows (M.valid_seed o hg) ((h.onPlug _).mono (seed g).socket_in)).approx
  rw [Board.jobs_only,seed_job,← Op.load_sup,M.inPlug (hg.sup hh),M.inPlug hg] at e
  exact e

end Market
end OAI.NumberTheory.EllipticRank.Engine
