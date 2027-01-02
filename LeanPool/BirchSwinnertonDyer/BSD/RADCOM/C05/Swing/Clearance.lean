/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.NoTwo
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Width
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Arr

/-!
# Clearance input for retaining width
-/

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR Sheet PermCharge

public theorem Sheet.noTwo_of_linear (C : Sheet) (K : Type*) [Field K] [CharZero K]
    [C.Linear K] : C.NoTwo := by
  intro X x hx heq
  rw [← Ob.id_apply hx, ← Linear.one (K := K), ← add_halves (1 : K),
    Linear.add, Arr.add_apply (.refl _), ← map_add, heq, map_zero]

/-- The statement that permutation objects with good width admit blocks matching the images of the
inclusions and widths. -/
public class Clearance : Prop where
  gives {C : Sheet} [C.Length] [C.Complete] [C.Ab]
      {ι : Type} {I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
      {P : PermObj C ι I} {K γ : ℝ} {n : ℕ}
      (h2 : C.NoTwo) (hK : 1 ≤ K) (hw : P.GoodWidth K γ n) :
    ∃ b : OAI.NumberTheory.ShaFiniteness.Blocks (Set.Iic P.X.total.full) ι,
      (∀ i, (b.block i).val = (P.X.inc i).im) ∧
      (∀ Y a, P.X.width Y a = b.width Y a) ∧
      ∀ z : Signs I, ∀ S : Sublattice (Set.Iic P.X.total.full),
        (∀ i, b.block i ∈ S) → (∀ t, cut P.F t ∈ S) →
        ∃ Y : P.X.total.Flag, OAI.NumberTheory.ShaFiniteness.Simple Y ∧ (∀ t, cut Y t ∈ S) ∧
          dist P.F Y ≤ 100 * K * Real.sqrt P.X.total.rk ∧
          P.X.width Y (fun i => single (P.π i) z) ≤ 0

end OAI.NumberTheory.BSD.RADCOM
