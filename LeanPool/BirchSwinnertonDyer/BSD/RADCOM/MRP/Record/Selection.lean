/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Statement

/-! # Record selection statement -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.MRP

/-- Selection property: valid displays over objects of good width admit a selection with constants
improved from `K, γ` to `K', γ'`. -/
def Selects (K γ K' γ' κ : ℝ) : Prop :=
  ∀ {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength]
    {J Λ I : Type} [Fintype J] [Fintype Λ] [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} {P : PermObj C Λ I} {t : Test C J} {π : Λ → Equiv.Perm J}
    {d : Display t P.X π} {ε : ℝ} {cost : Record J → ℝ},
    0 < n → P.GoodWidth K γ n → 0 < t.Z.rk → d.Valid →
    d.Accurate P.F (ε * Real.sqrt n) → ε ≤ κ →
    (∀ r, 0 ≤ cost r) → ∑ r, cost r ≤ κ * (t.Z.rk * P.X.total.rk) →
      ∃ r, (d.result r P.π P.F).GoodWidth K' γ' n ∧ cost r ≤ (d.Y r).total.rk

/-- Hypothesis class: for all `K ≥ 1`, `γ > 0` there are constants for which `Selects` holds. -/
class RecordSelection : Prop where
  selects {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ K' ≥ K, ∃ γ' > 0, ∃ κ > 0, Selects K γ K' γ' κ

end OAI.NumberTheory.BSD.RADCOM.MRP
