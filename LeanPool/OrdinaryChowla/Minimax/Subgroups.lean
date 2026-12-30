/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Forbidden.Forms
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the possible rational subgroups at a dimension drop

Choose one rational spanning list for each possible Lie subalgebra.
The matrix of its coordinates determines the subalgebra, even when
the list is redundant. The excluded vector does not affect the bound.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 Real

namespace Chowla.Minimax

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

private theorem subgroup_count {p : ℝ} (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) :
    (Forbidden.formBound (d * d) ⌊exp p⌋₊ : ℝ) ≤ exp ((p + 4) ^ 4) := by
  have he : 6 ≤ exp (p + 4) := by linarith [add_one_le_exp (p + 4)]
  have h₁ := Forbidden.formBound_le (m:=d * d) he
    ((Nat.floor_le (exp_pos p).le).trans (exp_le_exp.mpr (by linarith)))
  rw [← exp_natCast_mul] at h₁
  refine h₁.trans (exp_le_exp.mpr ?_)
  push_cast
  calc
    _ = 3 * d * d * (p + 4) := by ring
    _ ≤ (p + 4) * (p + 4) * (p + 4) * (p + 4) := by gcongr <;> linarith
    _ = _ := by ring

theorem subgroups (D : RationalFilteredNilmanifold L s d) (v : L)
    {p : ℝ} (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) :
    ∃ S : Finset (LieSubalgebra ℚ L), (S.card : ℝ) ≤ exp ((p + 4) ^ 4) ∧
      ∀ K, K ∈ S ↔ StepDrop.Small D K p ∧ v ∉ K := by
  let T := {K : LieSubalgebra ℚ L | StepDrop.Small D K p ∧ v ∉ K}
  choose b hb hw using fun K : T => K.property.1
  let f (K : T) := fun z : Fin d × Fin d => D.basis.repr (b K z.1) z.2
  have hf : Function.Injective f := by
    intro K M he
    have hb' : b K = b M := by
      funext i
      apply D.basis.repr.injective
      ext j
      exact congrFun he (i, j)
    apply Subtype.ext
    apply LieSubalgebra.toSubmodule_injective
    rw [← hb K, ← hb M, hb']
  obtain ⟨hfin, hcard⟩ := finite_card_bounded_height_arrays (Set.range f) ⌊exp p⌋₊ (by
    rintro _ ⟨K, rfl⟩ z
    exact (Subdirect.height_floor_exp _ _).mpr (hw K z.1 z.2))
  let e : T ≃ Set.range f := Equiv.ofInjective f hf
  let : Fintype (Set.range f) := hfin.fintype
  let : Finite T := Finite.of_injective e e.injective
  have ht : T.Finite := Set.toFinite _
  refine ⟨ht.toFinset, ?_, fun K => ht.mem_toFinset⟩
  have hcount : T.ncard = (Set.range f).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr e
  rw [← Set.ncard_eq_toFinset_card T ht, hcount]
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  exact (Nat.cast_le.mpr hcard).trans (subgroup_count hp hd)

end Chowla.Minimax
