/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup

/-! A coset fixed point when the largest prime power dividing the group order is p. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sep32

open Equiv

open scoped Classical in
private theorem fixed {p : ℕ} [hp : Fact p.Prime] {α : Type} [Finite α]
    {σ : Perm α} (h : σ ^ p = 1) (nd : ¬p ∣ Nat.card α) : ∃ x, σ x = x := by
  let := Fintype.ofFinite α
  by_contra! hmove
  have H : σ.supportFinset = Finset.univ := by
    ext x
    simp [hmove x]
  apply nd
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← H, ← Equiv.Perm.sum_cycleType]
  exact Multiset.dvd_sum fun n hn => (Equiv.Perm.pow_prime_eq_one_iff.mp h n hn) ▸ dvd_rfl

open scoped Classical in
/-- Two elements of order p can be aligned up to a choice of generator when
the group order is not divisible by p². The second element need only have
order dividing p. -/
theorem align {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (small : ¬ p * p ∣ Nat.card G) {r q : G} (hr : orderOf r = p) (hq : q ^ p = 1) :
    ∃ (g : G) (a : ℕ), a < p ∧ g⁻¹ * (q * g) = r ^ a := by
  let H := Subgroup.zpowers r
  have index : ¬ p ∣ Nat.card (G ⧸ H) := by
    intro h
    apply small
    have eq : Nat.card H = p := (Nat.card_zpowers r).trans hr
    rw [← H.card_mul_index, H.index_eq_card, eq]
    exact mul_dvd_mul dvd_rfl h
  let ψ := MulAction.toPermHom G (G ⧸ H)
  have hψ : ψ q ^ p = 1 := by rw [← map_pow, hq, map_one]
  obtain ⟨ξ,hξ⟩ := fixed hψ index
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective ξ
  have hg : g⁻¹ * (q * g) ∈ H := QuotientGroup.eq.mp hξ.symm
  have hmem := mem_zpowers_iff_mem_range_orderOf.mp hg
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hmem
  exact ⟨g,a,hr ▸ Finset.mem_range.mp ha,he.symm⟩

end LeanPool.ShortBinaryCodes.General.Sep32
