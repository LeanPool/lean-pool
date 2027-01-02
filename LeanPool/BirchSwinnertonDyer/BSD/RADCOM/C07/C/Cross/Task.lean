/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Cross.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Five-cable test criterion
-/

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.Braid

/-- Theorem interface stating the five-cable test criterion for a valid bench with the required
links and visible packets. -/
public class BenchTheory : Prop where
  test {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.C.Linear KB] [W.C.Compatible KB]
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C}
    {J : Type} [Infinite J] {F : Bench T W.C J}
    (e : Engine d ω Y) (h : F.Valid d ω) {a p} (links : F.Links d ω Y a p)
    {s S t T' : ℍ}
    (left : F.L.Visible ω F.x.y s S) (right : F.R.Visible ω F.x.w t T')
    (hs : s ≠ 0) (hT : T' ≠ 0) :
    s⁻¹ * S - (a : ℍ) + (p : ℍ) * (T'⁻¹ * t) = 0

end OAI.NumberTheory.BSD.RADCOM.Braid
