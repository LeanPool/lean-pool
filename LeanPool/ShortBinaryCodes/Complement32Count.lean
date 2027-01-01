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

public import LeanPool.ShortBinaryCodes.Complement32Graph

/-! Among all complementary subspaces, precisely the coordinate sections
have a zero coordinate. No choice of generator matrix is counted. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open Finset
noncomputable section

theorem graph_zero_iff (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) (i : Fin 32) :
    (∀ x : graph C f, x.val i = 0) ↔ f = coordinate C i := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have z := h ⟨_,x,rfl⟩
    change x.val i + f x * 1 = 0 at z
    rw [mul_one, (show ∀ a b : ZMod 2, a + b = 0 ↔ a = b by decide)] at z
    exact z.symm
  · rintro rfl
    exact graph_coordinate_zero C i

open scoped Classical in
theorem zero_position_iff (D : Space 32) (hd : ones ∈ D) (E : Space 32)
    (he : IsComplement D E) (i : Fin 32) :
    (∀ x : E, x.val i = 0) ↔ E = graph D (coordinate D i) := by
  have hc : IsComplement (extension D) E := by rw [extension_eq_self D hd]; exact he
  obtain ⟨f,rfl⟩ := graph_exists D E hc
  constructor
  · intro h
    rw [(graph_zero_iff D f i).mp h]
  · intro h
    rw [h]
    exact graph_coordinate_zero D i

open scoped Classical in
theorem zeros_pos_iff (E : Space 32) :
    0 < zeros E ↔ ∃ i : Fin 32, ∀ x : E, x.val i = 0 := by
  let : Fintype E := Fintype.ofFinite E
  simp only [zeros, card_pos, Finset.Nonempty, mem_filter, mem_univ, true_and]

theorem zeros_le_one (E : Space 32) (hw : Allowed E) (hk : Module.finrank (ZMod 2) E = 10) :
    zeros E ≤ 1 := by
  rcases spectrum E hw hk with h|h <;> have := h.1 <;> omega

theorem graph_zeros_eq_one_iff (C : Space 32) (hw : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) (f : C →ₗ[ZMod 2] ZMod 2) :
    zeros (graph C f) = 1 ↔ ∃ i : Fin 32, f = coordinate C i := by
  obtain ⟨hd,hdim⟩ := extension_spec C hw hk
  obtain ⟨ha,hk'⟩ := complement_spec _ hd hdim _ (graph_complement C (allowed_avoids_ones C hw) f)
  have bound := zeros_le_one _ ha hk'
  have e : zeros (graph C f) = 1 ↔ 0 < zeros (graph C f) := by omega
  rw [e, zeros_pos_iff]
  exact exists_congr (graph_zero_iff C f)

open scoped Classical in
private theorem zero_unique (E : Space 32) (h : zeros E = 1)
    (i j : Fin 32) (hi : ∀ x : E, x.val i = 0) (hj : ∀ x : E, x.val j = 0) : i = j := by
  let : Fintype E := Fintype.ofFinite E
  have le : zeros E ≤ 1 := h.le
  unfold zeros at le
  exact Finset.card_le_one.mp le i (mem_filter.mpr ⟨mem_univ i,hi⟩)
    j (mem_filter.mpr ⟨mem_univ j,hj⟩)

/-- Bijection between the 32 positions and all one-zero-column complements. -/
theorem coordinate_bijective (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) :
    ∃ e : Fin 32 ≃ {E : Space 32 // IsComplement D E ∧ zeros E = 1},
      ∀ i, (e i).val = graph D (coordinate D i) := by
  have hit (i : Fin 32) : zeros (graph D (coordinate D i)) = 1 := by
    obtain ⟨ha,hn⟩ := complement_spec D hd hk _ (coordinate_complement D hd.1 i)
    have le := zeros_le_one _ ha hn
    have pos := (zeros_pos_iff _).mpr ⟨i, graph_coordinate_zero D i⟩
    omega
  let q : Fin 32 → {E : Space 32 // IsComplement D E ∧ zeros E = 1} :=
    fun i => ⟨_, coordinate_complement D hd.1 i, hit i⟩
  have bij : Function.Bijective q := by
    constructor
    · intro i j h
      have he : graph D (coordinate D i) = graph D (coordinate D j) := congrArg Subtype.val h
      apply zero_unique _ (hit i) i j (graph_coordinate_zero D i)
      rw [he]
      exact graph_coordinate_zero D j
    · rintro ⟨E,he,hz⟩
      obtain ⟨i,hi⟩ := (zeros_pos_iff E).mp (by omega)
      exact ⟨i, Subtype.ext ((zero_position_iff D hd.1 E he i).mp hi).symm⟩
  exact ⟨Equiv.ofBijective q bij, fun _ => rfl⟩

private theorem split_card (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11)
    (ht : Nat.card {E : Space 32 // IsComplement D E} = 1024)
    (ho : Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 1} = 32) :
    Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 0} = 992 := by
  let : Finite {E : Space 32 // IsComplement D E} :=
    Nat.finite_of_card_ne_zero (by rw [ht]; decide)
  let p := fun e : {E : Space 32 // IsComplement D E} => zeros e.val = 1
  have split := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, ht] at split
  have e : ∀ e : {E : Space 32 // IsComplement D E}, ¬ p e ↔ zeros e.val = 0 := by
    intro e
    obtain ⟨ha,hn⟩ := complement_spec D hd hk e.val e.property
    have b := zeros_le_one _ ha hn
    unfold p
    omega
  have l : Nat.card {e // p e} = 32 :=
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (IsComplement D)
      (fun E => zeros E = 1))).trans ho
  have r : Nat.card {e // ¬ p e} =
      Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 0} :=
    Nat.card_congr ((Equiv.subtypeEquivRight e).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsComplement D) (fun E => zeros E = 0)))
  rw [l, r] at split
  omega

open scoped Classical in
/-- Counts for an arbitrary length-32 extension satisfying the five-weight restriction. -/
theorem selfComplementary (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : ComplementCounts D := by
  have total : Nat.card {E : Space 32 // IsComplement D E} = 1024 := by
    have he := coordinate_complement D hd.1 0
    obtain ⟨_,hc⟩ := complement_spec D hd hk _ he
    have h := complement_card _ he.avoids
    rw [he.2, hc] at h
    exact h
  have one : Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 1} = 32 := by
    obtain ⟨e,_⟩ := coordinate_bijective D hd hk
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨complement_spec D hd hk, total, one, split_card D hd hk total one⟩

/-- Counts inside the extension of an arbitrary optimal code. -/
theorem complements (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    ComplementCounts (extension C) := by
  obtain ⟨hd,hn⟩ := extension_spec C hw hk
  exact selfComplementary _ hd hn

end
end LeanPool.ShortBinaryCodes.General.Sharp32
