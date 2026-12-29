/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Rows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Jet
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Tile.Box
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.JetRowAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.JetProviders

/-! # Consequences of `JetRowAPI` -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open NumberField OAI.NumberTheory.RankCircuits
open scoped TensorProduct

universe u

lemma exists_jet_rows
    {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (σ : F →+* Cp p) (q : ℕ) (R : ℝ) :
    ∃ rs : List (Row p (𝓞 F)), ∀ a ≤ R, (Rows.uniform rs a).ker = jet σ 0 q a := by
  obtain ⟨l,hl⟩ := exists_nat_gt (R / Real.log p.val)
  obtain ⟨rs, hrs⟩ := JetRowAPI.conversion σ (Nat.le_add_right q l) rfl
  refine ⟨rs.map fun r => r.comp (OAI.NumberTheory.HeckeWeil.Tile.code F _), fun a ha => ?_⟩
  have hpos := W.log_pos p
  have had : a ≤ (((q+l : ℕ) : ℝ)-q+1) * Real.log p.val := by
    apply (ha.trans ((div_lt_iff₀ hpos).mp hl).le).trans
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hpos.le
  simpa [Rows.comp, Rows.uniform, Function.comp_def] using hrs.ker_code had

end OAI.NumberTheory.BSD.RADCOM.Witt
