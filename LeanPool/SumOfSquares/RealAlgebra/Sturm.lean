/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import TauCeti.Algebra.Polynomial.Sturm.Infinity
public import TauCeti.Algebra.Polynomial.Sturm.Sequence

/-!
# Roots in real closed extensions

* `Polynomial.card_roots_toFinset_map_eq`: a polynomial over an ordered field `E` has as many
  distinct roots in any two real closed ordered fields that `E` embeds in by strictly monotone
  ring homs. By Sturm's theorem (TauCeti's `TauCeti.Sturm.card_roots_toFinset_univ`), each count is
  the difference of the sign variations at `-∞` and `+∞` of the Sturm sequence of `p, p'`, which
  is computed in `E`: Sturm sequences commute with ring homs (`TauCeti.Sturm.sturmSeq_map`), and
  strictly monotone ones keep the signs of leading coefficients
  (`TauCeti.Sturm.signVariationsAtTop_map`, `TauCeti.Sturm.signVariationsAtBot_map`).
* `Polynomial.exists_isRoot_map_of_exists_isRoot`: in particular a root in one gives a root in the
  other.

No compatibility of the order of `E` with its field operations is assumed: the strictly monotone
ring homs into ordered fields force it.
-/

@[expose] public section

namespace Polynomial

variable {E K U : Type*} [Field E] [LinearOrder E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field U] [LinearOrder U] [IsStrictOrderedRing U] [IsRealClosed U]

/-- A polynomial over an ordered field has as many distinct roots in any two real closed ordered
fields that the field embeds in by strictly monotone ring homs. -/
theorem card_roots_toFinset_map_eq (i : E →+* K) (hi : StrictMono i) (j : E →+* U)
    (hj : StrictMono j) (p : E[X]) :
    (p.map i).roots.toFinset.card = (p.map j).roots.toFinset.card := by
  have hK := TauCeti.Sturm.card_roots_toFinset_univ (p.map i)
  have hU := TauCeti.Sturm.card_roots_toFinset_univ (p.map j)
  rw [derivative_map, sturmSeq_map, TauCeti.Sturm.signVariationsAtBot_map _ _ hi,
    TauCeti.Sturm.signVariationsAtTop_map _ _ hi] at hK
  rw [derivative_map, sturmSeq_map, TauCeti.Sturm.signVariationsAtBot_map _ _ hj,
    TauCeti.Sturm.signVariationsAtTop_map _ _ hj] at hU
  exact_mod_cast hK.symm.trans hU

/-- A polynomial over an ordered field with a root in one real closed ordered extension has a root
in every other. -/
theorem exists_isRoot_map_of_exists_isRoot (i : E →+* K) (hi : StrictMono i) (j : E →+* U)
    (hj : StrictMono j) {p : E[X]} (h : ∃ x, (p.map i).IsRoot x) : ∃ y, (p.map j).IsRoot y := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := h
  have hx' : x ∈ (p.map i).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hp)]
    exact hx
  have hpos : 0 < (p.map j).roots.toFinset.card := by
    rw [← card_roots_toFinset_map_eq i hi j hj p]
    exact Finset.card_pos.mpr ⟨x, hx'⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hp)] at hy
  exact ⟨y, hy⟩

end Polynomial
