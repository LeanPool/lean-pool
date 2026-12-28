/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexClique
public import LeanPool.PuncturedSimplex.FinitePalette
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.StdBasis

/-! A large collection of puncture-free cosets forces a maximizing character. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem card_forms [Fintype (Form V)] : Fintype.card (Form V) = Fintype.card V := by
  let b := Module.finBasis (ZMod 2) V
  let e := (b.constr (M' := ZMod 2) (ZMod 2)).toEquiv
  rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  exact (Module.card_eq_pow_finrank (K := ZMod 2) (V := V)).symm

open Classical in
theorem large_complement (U W : Submodule (ZMod 2) V) (cw : IsCompl U W) :
    Fintype.card U * Fintype.card W = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      ← Submodule.finrank_add_eq_of_isCompl cw, pow_add,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := U),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := W)]

omit [Fintype V] in
private theorem cross {U W : Submodule (ZMod 2) V} (cw : IsCompl U W)
    {x y : W} (ne : x ≠ y) : x.val + y.val ∉ U := by
  intro h
  have z := Submodule.disjoint_def.mp cw.disjoint _ h (W.add_mem x.property y.property)
  apply ne
  apply Subtype.ext
  calc
    _ = x.val + (y.val + y.val) := by rw [add_own, add_zero]
    _ = _ := by rw [← add_assoc, z, zero_add]

/-- Number used to force a monochromatic collection of cosets. -/
def crowd (m : ℕ) := m * paletteBound m (m + 2)

open Classical in
theorem local_peak {d : V → ℤ} (good : ∀ a, 0 ≤ coeff d ⊤ a)
    (U : Submodule (ZMod 2) V)
    (off : ∀ x ∉ U, d x = 1 ∨ d x = -1)
    (many : crowd (Fintype.card U) ≤ Fintype.card V) :
    ∃ b : Form U, (Fintype.card U : ℤ) ≤ traceSum d U b 0 := by
  by_contra! small
  have need (w : V) : ∃ b : Form U, w ∉ U → traceSum d U b w < 0 := by
    by_cases h : w ∈ U
    · exact ⟨0, fun e => absurd h e⟩
    by_contra! f
    have vals (u : U) : d (w + u.val) = 1 ∨ d (w + u.val) = -1 := by
      apply off
      intro bad
      apply h
      simpa only [add_assoc, add_own, add_zero] using U.add_mem bad u.property
    obtain ⟨b, hb⟩ := flat_sign_spectrum (fun u : U => d (w + u.val)) vals
      (fun b => (f b).2)
    exact not_lt_of_ge (hb.trans (trace_le good b w)) (small b)
  choose paint step using need
  obtain ⟨W, cw⟩ := U.exists_isCompl
  let _ := allForms (V := U)
  have h : paletteBound (Fintype.card (Form U)) (Fintype.card U + 2) ≤ Fintype.card W := by
    rw [card_forms]
    apply le_of_mul_le_mul_left _ (show 0 < Fintype.card U from Fintype.card_pos)
    rw [large_complement U W cw]
    exact many
  obtain ⟨b, T, size, st⟩ := palette_clique _ (fun x y : W => paint (x.val + y.val))
    (fun x y => by rw [add_comm]) h
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  apply no_negative_clique good b (T.map e)
  · rw [card_map, size]
    have := small b
    omega
  · rw [card_map, size]; omega
  · intro u hu v hv ne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have diff : x ≠ y := fun q => ne (congrArg e q)
    rw [← st x hx y hy diff]
    exact step _ (cross cw diff)

end
end ThreeWeight.General.IntegralWalsh
