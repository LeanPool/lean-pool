/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Data.EReal.Basic

/-!
# Definition of truncation versions

`IsTruncationRep` relates the truncations of an extended-real function to its zero-trace Sobolev
classes.

* `IsTruncationRep Q p u ū` (spec `IsTruncationRep`): `1 < p`, `u` never `⊥` on `Q`, `ū` Borel on
  the subtype `Q`, and for every `k > 0` the real cap `min(u, k)` lies in `W^{1,p}_loc(Q)` and has
  a version `z`, Borel on `Q` and quasi continuous on every `D ⋐ Q`, with `min(ū, k) = z` quasi
  everywhere on `Q`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Testing

/-- `ū` is a truncation version of `u` on the open `Q` (spec `IsTruncationRep`): `ū` is Borel on
`Q`, and for every `k > 0` the real cap `min(u, k)` lies in `W^{1,p}_loc(Q)` and has a version `z`,
Borel on `Q` and quasi continuous on every `D ⋐ Q`, with `min(ū, k) = z` quasi everywhere on
`Q`. It first requires `1 < p` and that the original `u` is never `-∞` on `Q`, so neither the
endpoint `p = 1` nor a bottom input turned into zero by `toReal` is admitted. -/
def IsTruncationRep {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (u ū : (Fin n → ℝ) → EReal) : Prop :=
  1 < p ∧ (∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ (⊥ : EReal)) ∧
  Measurable (fun x : (Q : Set (Fin n → ℝ)) => ū x) ∧
    ∀ k : ℝ, 0 < k → ∃ z : (Fin n → ℝ) → ℝ,
      (∃ H : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolevLoc Q p Fact.out (fun x => (min (u x) (k : EReal)).toReal) H) ∧
      z =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => (min (u x) (k : EReal)).toReal) ∧
      Measurable (fun x : (Q : Set (Fin n → ℝ)) => z x) ∧
      (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
        closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
        IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) z) ∧
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => min (ū x) (k : EReal) = (z x : EReal))

end PLaplace.Testing

end
