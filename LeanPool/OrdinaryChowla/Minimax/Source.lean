/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Catalogue
public import LeanPool.OrdinaryChowla.Direct.NativeSource

/-! # Both approximation estimates for the native source -/

@[expose] public section
namespace Chowla.Minimax
open Direct Wave

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff Roster.fin

variable {A : Source} {s : ℕ} {q : ℝ}

theorem uses_source (B : Roster s q) (S : B.Selection) : Uses B (B.source S) := by
  intro u hu hn
  obtain ⟨i, a, ha, g, hg⟩ := ((B.source_mem_iff S u).mp hu).resolve_left hn
  exact ⟨i, a, fun t => (B.source_mem_iff S _).mpr (Or.inr ⟨i, a, ha, t, rfl⟩), g, hg⟩

theorem lifts_of_native_source (hu : NativeSource s q A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  obtain ⟨B, S, rfl⟩ := hu
  exact lifts_of_roster B _ (uses_source B S) h

theorem estimates_of_native_source (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hu : NativeSource s q A) (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c := by
  obtain ⟨B, S, rfl⟩ := hu
  exact estimates_of_roster B _ hs hA (uses_source B S) hi h

end Chowla.Minimax
