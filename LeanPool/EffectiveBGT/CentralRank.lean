/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.CentralRankStatement
public import LeanPool.EffectiveBGT.CentralSet
public import LeanPool.EffectiveBGT.CentralTorsion
public import LeanPool.EffectiveBGT.QuasiRank

/-! Logarithmic class and subgroup rank outside finite central
torsion, for general noncommutative approximate groups. -/

@[expose] public noncomputable section
namespace BGT
open Layers Root Finset
open scoped Pointwise


open Classical in
theorem corollary12CentralRank : Corollary12CentralRank := by
  intro K _ k u G inst dec A one sym cover
  obtain ⟨X, card, cov⟩ := cover
  have cx : X.card ≤ k := (Nat.cast_le.mp (card.trans (Nat.le_ceil _))).trans (le_max_right _ _)
  obtain ⟨lo, lim⟩ := quasi_scale k
  have c := trim sym card cov
  have h := global_covered one sym c
  obtain ⟨Y, subY, cy, covY⟩ := c
  have cube : (Y : Set G) ⊆ (Global.total G).power A 3 := by rw [Global.power]; exact subY
  have cov₀ : (Global.total G).pair A A ⊆ (Global.total G).pair Y A := by
    rw [sq] at covY
    exact fun _ hx => mem_mul.mp (covY (mem_mul.mpr hx))
  have cy' : Y.card ≤ k := (Nat.cast_le.mp (cy.trans (Nat.le_ceil _))).trans (le_max_right _ _)
  obtain ⟨T, alpha, st, ⟨I, hn, r, fin, sub, br, a, rk⟩, room, sz, c, few⟩ :=
    central_set h lo lim cube cov₀ cy'
  obtain ⟨J, nj, le, fj, torsion, tf, nil⟩ := finite_factor fin a
  obtain ⟨d, bd, cls, rd⟩ := image_rank one sym cov cx lim alpha.unit st room
    (QuotientGroup.mk' J) (QuotientGroup.mk'_surjective _) tf nil
  obtain ⟨L, nl, il, lj, fl, eq, joint⟩ := central_torsion le fj rk rd
  let V := Layers.span T
  have low : Group.IsNilpotent (V ⧸ I) := ⟨r + 1, a.top⟩
  refine ⟨V, I, L, J, hn, nl, nj, T, r, d, alpha.unit, alpha.inv, st, room _ le_rfl, rfl, sz, c,
      few,
    fin, sub, Global.virtually I low, il, lj, fl, fj, torsion, eq, br, a.top, fun S => rk S le_top,
    bd, cls, fun S => rd S le_top,?_, fun S => joint S le_top⟩
  rw [pow_add]
  exact (Nat.mul_le_mul br bd).trans_eq (by change 2 * k ^ 7 * k ^ 7 = _; ring)

end BGT
