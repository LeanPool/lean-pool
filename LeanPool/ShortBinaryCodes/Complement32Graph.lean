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

public import LeanPool.ShortBinaryCodes.Complement32Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Data.Fintype.Pi

/-! Complements as actual subspaces. Each has a unique linear graph parameter. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
noncomputable section

private theorem flip_twice (x : Fin 32 → ZMod 2) (a : ZMod 2) :
    x + a • ones + a • ones = x := by
  rw [add_assoc, ← add_smul, (show ∀ t : ZMod 2, t + t = 0 by decide) a, zero_smul,
    add_zero]

open scoped Classical in
/-- In a space avoiding the all-ones vector there is at most one choice
of a scalar that moves a given word into that space. -/
theorem scalar_unique {E : Space 32} (h : ones ∉ E) {x : Fin 32 → ZMod 2}
    {a b : ZMod 2} (ha : x + a • ones ∈ E) (hb : x + b • ones ∈ E) : a = b := by
  by_contra hn
  have diff : (a-b) • ones ∈ E := by
    rw [show (a-b) • ones = (x + a • ones) - (x + b • ones) by rw [sub_smul]; abel]
    exact E.sub_mem ha hb
  exact h ((E.smul_mem_iff (sub_ne_zero.mpr hn)).mp diff)

open scoped Classical in
/-- There is a unique representative in any complement of each class modulo the line. -/
theorem IsComplement.unique_scalar {D E : Space 32} (he : IsComplement D E)
    {y : Fin 32 → ZMod 2} (hy : y ∈ D) : ∃! a : ZMod 2, y + a • ones ∈ E := by
  rw [← he.2] at hy
  obtain ⟨x,a,rfl⟩ := (mem_extension_iff E y).mp hy
  have mem : x.val + a • ones + a • ones ∈ E := by
    rw [flip_twice]
    exact x.property
  exact ⟨a, mem, fun _ hb => scalar_unique he.avoids hb mem⟩

theorem extension_graph (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) :
    extension (graph C f) = extension C := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro _ ⟨x,rfl⟩
    exact (mem_extension_iff C _).mpr ⟨x, f x, rfl⟩
  · refine sup_le ?_ le_sup_right
    intro x hx
    let u : C := ⟨x,hx⟩
    exact (mem_extension_iff (graph C f) _).mpr
      ⟨⟨twist C f u,u,rfl⟩, f u, flip_twice x (f u)⟩

open scoped Classical in
theorem graph_complement (C : Space 32) (hc : ones ∉ C)
    (f : C →ₗ[ZMod 2] ZMod 2) : IsComplement (extension C) (graph C f) := by
  refine ⟨(disjoint_line_iff _).mpr ?_, extension_graph C f⟩
  rintro ⟨x,hx⟩
  change x.val + f x • ones = ones at hx
  have zero : x = 0 := by
    apply Subtype.ext
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (f x) with h|h
    · rw [h,zero_smul,add_zero] at hx
      exact (hc (hx ▸ x.property)).elim
    · rw [h,one_smul] at hx
      exact add_right_cancel (hx.trans (zero_add ones).symm)
  rw [zero,map_zero,zero_smul,add_zero] at hx
  exact ones_ne_zero hx.symm

/-- The graph indexed by coordinate i vanishes at that position. -/
theorem graph_coordinate_zero (C : Space 32) (i : Fin 32) :
    ∀ x : graph C (coordinate C i), x.val i = 0 := by
  rintro ⟨_,x,rfl⟩
  change x.val i + x.val i * 1 = 0
  rw [mul_one]
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _

open scoped Classical in
/-- Every space containing the all-ones vector has a complement vanishing
at any prescribed position, by projection along that vector. -/
theorem coordinate_complement (D : Space 32) (hd : ones ∈ D) (i : Fin 32) :
    IsComplement D (graph D (coordinate D i)) := by
  refine ⟨(disjoint_line_iff _).mpr ?_, (extension_graph _ _).trans (extension_eq_self D hd)⟩
  intro h
  exact one_ne_zero (show (1 : ZMod 2) = 0 from graph_coordinate_zero D i ⟨ones,h⟩)

open scoped Classical in
theorem graph_injective (C : Space 32) (hc : ones ∉ C) : Function.Injective (graph C) := by
  intro f g h
  apply LinearMap.ext
  intro x
  apply scalar_unique (graph_complement C hc g).avoids (x := x.val)
  · rw [← h]
    exact ⟨x,rfl⟩
  · exact ⟨x,rfl⟩

open scoped Classical in
theorem graph_exists (C E : Space 32) (he : IsComplement (extension C) E) :
    ∃ f : C →ₗ[ZMod 2] ZMod 2, graph C f = E := by
  have hit (x : C) : ∃ a : ZMod 2, x.val + a • ones ∈ E :=
    (he.unique_scalar (le_extension C x.property)).exists
  choose g hg using hit
  let f : C →ₗ[ZMod 2] ZMod 2 := {
    toFun := g
    map_add' := by
      intro x y
      apply scalar_unique he.avoids (hg (x+y))
      change x.val + y.val + (g x + g y) • ones ∈ E
      rw [add_smul, add_add_add_comm]
      exact E.add_mem (hg x) (hg y)
    map_smul' := by
      intro r x
      apply scalar_unique he.avoids (hg (r • x))
      change r • x.val + (r • g x) • ones ∈ E
      rw [smul_assoc, ← smul_add]
      exact E.smul_mem r (hg x) }
  refine ⟨f, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hg x
  · intro y hy
    obtain ⟨x,a,rfl⟩ := (mem_extension_iff C y).mp (he.le hy)
    have e : f x = a := scalar_unique he.avoids (hg x) hy
    exact ⟨x, by change x.val + f x • ones = _; rw [e]⟩

open scoped Classical in
/-- The equivalence has the actual graph as its forward value. -/
theorem graph_bijective (C : Space 32) (hc : ones ∉ C) :
    ∃ e : (C →ₗ[ZMod 2] ZMod 2) ≃ {E : Space 32 // IsComplement (extension C) E},
      ∀ f, (e f).val = graph C f := by
  let q : (C →ₗ[ZMod 2] ZMod 2) → {E : Space 32 // IsComplement (extension C) E} :=
    fun f => ⟨graph C f, graph_complement C hc f⟩
  have bij : Function.Bijective q := by
    constructor
    · intro f g h
      exact graph_injective C hc (congrArg Subtype.val h)
    · rintro ⟨E,he⟩
      obtain ⟨f,hf⟩ := graph_exists C E he
      exact ⟨f, Subtype.ext hf⟩
  exact ⟨Equiv.ofBijective q bij, fun _ => rfl⟩

open scoped Classical in
theorem complement_card (C : Space 32) (hc : ones ∉ C) :
    Nat.card {E : Space 32 // IsComplement (extension C) E} =
      2 ^ Module.finrank (ZMod 2) C := by
  obtain ⟨e,_⟩ := graph_bijective C hc
  let : Finite (C →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : C →ₗ[ZMod 2] ZMod 2 => (f : C → ZMod 2))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (C →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    Module.finrank_linearMap_self, ZMod.card]

end
end LeanPool.ShortBinaryCodes.General.Sharp32
