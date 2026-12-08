/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackRuns

/-!
# Heads to logspace: the simulation from the compiler hypothesis

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Applying the
numeric track compiler to the head-machine simulation gives
`HolzerHeadsToLogspaceStatement`.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- Holzer, Theorem 6 (Hartmanis): the numeric simulator and the
track compiler give one uniform TM for the entire language. The
clock makes it a decider even if the original head machine loops. -/
theorem headsToLogspace_machine (hcompile : TrackCompileStatement)
    {k q : ℕ} (M : HolzerMachine Bool k q) :
    ∃ T : Machine,
      (HolzerDeterministic M.instruction → T.Deterministic) ∧
      T.Decides (HolzerUniformLanguage M) ∧
      ∀ w : List Bool, T.UsesSpace w (4 * logBound w.length) := by
  obtain ⟨T, hdet, hacc, hhalt, hspace⟩ :=
    hcompile (HeadsRegister k q) (HeadsLabel k q) (headsTrackMachine M)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro hd
    exact hdet (headsTrack_det M hd)
  · intro w
    exact ⟨hhalt w (headsTrack_halts M w),
      (hacc w).trans (headsTrack_accepts M w)⟩
  · intro w n c hc
    have hs := hspace w (headsWidth w.length) (headsTrack_width M w) n c hc
    exact lt_of_lt_of_le hs (headsWidth_space w.length)

/-- Holzer, Theorem 6, forward half, for the frozen deterministic
and nondeterministic two-way head classes. The compiler hypothesis
is the only external supplier in this theorem. -/
theorem headsToLogspace_of_compile :
    TrackCompileStatement → HolzerHeadsToLogspaceStatement := by
  intro hcompile
  constructor
  · intro k _hk A hA
    obtain ⟨_, _, _, q, M, hd, _, he⟩ := hA
    obtain ⟨T, hdet, hdec, hspace⟩ := headsToLogspace_machine hcompile M
    have hdecA : T.Decides A := by
      rw [← he]
      exact hdec
    exact ⟨4, by decide, T, hdet (hd rfl), hdecA, hspace⟩
  · intro k _hk A hA
    obtain ⟨_, _, _, q, M, _, _, he⟩ := hA
    obtain ⟨T, _, hdec, hspace⟩ := headsToLogspace_machine hcompile M
    have hdecA : T.Decides A := by
      rw [← he]
      exact hdec
    exact ⟨4, by decide, T, hdecA, hspace⟩


end Agafonov.Holzer
