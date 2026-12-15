/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchExtendAction

/-! No new torsion enters when adjoining an infinite cyclic layer. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular.Layer
open SemidirectProduct

theorem finite_tail {H : Type} [Group H] {φ : Multiplicative ℤ →* MulAut H}
    (z : H ⋊[φ] Multiplicative ℤ) (fin : IsOfFinOrder z) :
    ∃ x : H, IsOfFinOrder x ∧ inl x = z := by
  obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have v : z ∈ (inl : H →* H ⋊[φ] Multiplicative ℤ).range := by
    rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← pow_eq_one_iff_left p.ne',
      ← map_pow, e, map_one]
  obtain ⟨x, rfl⟩ := v
  refine ⟨x, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, p, inl_injective (φ := φ) ?_⟩, rfl⟩
  rw [map_pow, e, map_one]

end BGT.Local.Paths.Regular.Layer
