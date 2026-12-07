/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Nth

/-!
# Binary operations for Kamae's Section 5

The rank, support enumerator, writing, coordinatewise product, restriction, and positive
lower-density notions used in Kamae (1973), Section 5, pp. 147–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter Topology

/-- The number of `true` entries strictly before `i`, denoted `A_α(i)` in
Kamae (1973), Section 5, p. 147. -/
def oneRank (x : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j => x j = true).card

/-- The support of a binary sequence is infinite, as required for restriction in
Kamae (1973), Section 5, p. 147. -/
def HasInfiniteOnes (x : ℕ → Bool) : Prop :=
  Set.Infinite {i : ℕ | x i = true}

/-- The position of the `k`-th `true` entry, totalized by `Nat.nth`, for the support
enumerator in Kamae (1973), Section 5, p. 147. -/
noncomputable def kthOne (x : ℕ → Bool) (k : ℕ) : ℕ :=
  Nat.nth (fun i => x i = true) k

/-- Write `payload` successively at the `true` positions of `mask`, the operation
`α ← β` in Kamae (1973), Section 5, equation (5.1). -/
def writeAlong (mask payload : ℕ → Bool) (i : ℕ) : Bool :=
  mask i && payload (oneRank mask i)

/-- Coordinatewise Boolean product, the operation `α * β` in Kamae (1973),
Lemma 5.1, p. 147. -/
def pointwiseAnd (α β : ℕ → Bool) (i : ℕ) : Bool :=
  α i && β i

/-- Read `α` at the successive `true` positions of `mask`, the restriction operation
`α | β` in Kamae (1973), Section 5, p. 147. -/
noncomputable def restrictAlong (α mask : ℕ → Bool) (k : ℕ) : Bool :=
  α (kthOne mask k)

/-- Positive lower density of `true` entries, condition (5.2) in Kamae (1973),
Section 5, pp. 148–149. -/
def HasPositiveLowerDensity (x : ℕ → Bool) : Prop :=
  0 < liminf
    (fun N : ℕ => (oneRank x N : ℝ) / (N : ℝ))
    Filter.atTop

/-- No entries occur before position zero; this is the zero boundary case of the rank
from Kamae (1973), Section 5, p. 147. -/
@[simp] theorem oneRank_zero (x : ℕ → Bool) :
    oneRank x 0 = 0 := by
  simp [oneRank]

/-- Extending the prefix by one position increments its rank exactly when the new bit is
`true`, as used throughout Kamae (1973), Section 5. -/
theorem oneRank_succ (x : ℕ → Bool) (i : ℕ) :
    oneRank x (i + 1) =
      oneRank x i + if x i = true then 1 else 0 := by
  classical
  unfold oneRank
  rw [Finset.range_add_one]
  by_cases h : x i = true <;> simp [h, Finset.filter_insert]

/-- Restriction evaluates the ambient sequence at the support enumerator, by the
restriction definition in Kamae (1973), Section 5, p. 147. -/
@[simp] theorem restrictAlong_apply
    (α mask : ℕ → Bool) (k : ℕ) :
    restrictAlong α mask k = α (kthOne mask k) := rfl

end Kamae1973
end Agafonov
