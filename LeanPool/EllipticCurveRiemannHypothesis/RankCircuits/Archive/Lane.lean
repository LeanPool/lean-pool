/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Record

/-! # Primality tests for the main station of an archive -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

namespace Archive

variable (z : Archive)

theorem main_primes (p : HPrime) : z.main.Has p ↔ p.num ≤ Q 100000000 :=
  Camp.main.mem_primes _

theorem main_n : z.main.n = pencilWidthN := rfl

theorem main_slots : hiSlot.Good z.main.u := by trop

end Archive

namespace Igneous

variable (E : EC.Env)

/-- Internal (nonstandard) version of the predicate `j.Test p` for hyperprimes `p`. -/
@[internal] def TestPrime (p : HPrime) := ★[j := job E](j.Test p)

end Igneous

namespace Archive

/-- At all sufficiently large retained primes on main, test units apply. -/
theorem main_test (z : Archive) (p : HPrime) (hp : z.main.Has p)
    (h : 1 ≺ p.num) : TestPrime z.E p := by
  have hcap := (z.main_primes p).mp hp
  have hab : std (z.E.C : ℝ) < p.num := by trop
  have hac : p.num ≤ master z.E := by trop
  standardize with hab hac
  exact ⟨fun hn => hab.not_ge (by exact_mod_cast z.E.bad_le _ hn),
    by exact_mod_cast hac⟩

end Archive
end OAI.NumberTheory.RankCircuits
