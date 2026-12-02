/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.TypeStar

/-!
# Circular displacements in `ZMod n`

Arithmetic of the circular displacement `|a.valMinAbs|` of `a : ZMod n`, and of a cell
coordinate that advances by one under a group element. These are the spacing estimates of
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1603–1654, for translations on a ring
of cells.

Moved from TNLean (`e113e005`): the arithmetic parts of
`TNLean/Lattice/TranslationSupercellSpacing.lean` and `TranslationFiniteOrbitSpacing.lean`.
-/

@[expose] public section

namespace ZMod

/-- Translation by the `k`-th power advances a cell coordinate by `k`.
Hastings, arXiv:cond-mat/0508554v3, lines 1603–1618. -/
theorem coordinate_pow_smul {V Γ : Type*} [Group Γ] [MulAction Γ V]
    {n : ℕ} (π : V → ZMod n) (e : Γ) (he : ∀ v, π (e • v) = π v + 1)
    (k : ℕ) (v : V) : π (e ^ k • v) = π v + (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, he, ih, Nat.cast_succ]; abel

/-- **Multiples of `q` reach far.** For `q ≥ 1` and residues `a`, `b` modulo `n`, some
`b + qt` lies at circular distance more than `n / 2 - q` from `a`. -/
theorem exists_lt_natAbs_valMinAbs_add {n : ℕ} [NeZero n] {q : ℕ} (hq : 0 < q)
    (a b : ZMod n) :
    ∃ t : ℕ, n / 2 < (b + ((q * t : ℕ) : ZMod n) - a).valMinAbs.natAbs + q := by
  have hn := NeZero.pos n
  set c := (b - a).val with hc
  have hcL : c < n := ZMod.val_lt (b - a)
  set h := n / 2 with hh
  have hhn : h ≤ n - h := by omega
  have hval (t : ℕ) : (b + ((q * t : ℕ) : ZMod n) - a).val = (q * t + c) % n := by
    rw [← ZMod.val_natCast, Nat.cast_add, hc, ZMod.natCast_zmod_val]
    congr 1
    abel
  simp only [ZMod.valMinAbs_natAbs_eq_min]
  by_cases hsmall : h < q
  · exact ⟨0, by omega⟩
  replace hsmall := not_lt.mp hsmall
  by_cases hch : c ≤ h
  · refine ⟨(h - c) / q, ?_⟩
    have h1 := Nat.div_mul_le_self (h - c) q
    have h2 := Nat.lt_div_mul_add (a := h - c) hq
    rw [mul_comm] at h1 h2
    rw [hval, Nat.mod_eq_of_lt (show q * ((h - c) / q) + c < n by omega)]
    omega
  · refine ⟨(n + h - c) / q, ?_⟩
    have h1 := Nat.div_mul_le_self (n + h - c) q
    have h2 := Nat.lt_div_mul_add (a := n + h - c) hq
    rw [mul_comm] at h1 h2
    set s := q * ((n + h - c) / q) + c
    have hs : s % n = s - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval, hs]
    omega

/-- A displacement `d` with `L ≤ d` and `d + L ≤ n` carries a coordinate within `L/2` of zero
to one at least `L/2` away. Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654, uses the
displacements `d = kL`, `1 ≤ k ≤ m`, with `2(m+1)L ≤ n`. -/
theorem natAbs_valMinAbs_add_ge_of_near {n L d : ℕ} [NeZero n]
    (hL : 0 < L) (hLd : L ≤ d) (hdn : d + L ≤ n)
    (a : ZMod n) (ha : a.valMinAbs.natAbs ≤ L / 2) :
    L / 2 ≤ (a + (d : ZMod n)).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min] at ha ⊢
  have hav := ZMod.val_lt a
  have hhalf : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
  have hval : (a + (d : ZMod n)).val = (a.val + d) % n := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hval]
  rcases min_le_iff.mp ha with ha | ha
  · rw [Nat.mod_eq_of_lt (by omega : a.val + d < n)]
    apply le_min <;> omega
  · have hge : n ≤ a.val + d := by omega
    have hlt : a.val + d - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    apply le_min <;> omega

end ZMod
