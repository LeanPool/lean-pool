/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs

/-! # Prelim: Ssec Local Reg -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `ssec:local-reg`: a local Sobolev function is a weak subsolution
(`.lt`), solution (`.eq`), or supersolution (`.gt`) for the centered field `b`. The inequality
cases use nonnegative smooth tests, with equality allowed in both inequalities. -/
def IsLocalWeakSolution {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hb : IsCenteredField Q p hp hpn b) (v : (Fin n → ℝ) → ℝ) (kind : Ordering) : Prop :=
  ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
    MemSobolevLoc Q p (by linarith) v G ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
          let pairing := ∫ x in (Q : Set (Fin n → ℝ)),
            dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
          match kind with
          | .lt => (∀ x, 0 ≤ φ x) → pairing ≤ 0
          | .eq => pairing = 0
          | .gt => (∀ x, 0 ≤ φ x) → 0 ≤ pairing

end PLaplace.Paper

end
