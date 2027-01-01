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

public import LeanPool.ShortBinaryCodes.CyclicCount
public import LeanPool.ShortBinaryCodes.Radius31
public import LeanPool.ShortBinaryCodes.Pad31Isomorphism

/-! Consequences with only a distance threshold and dimension as hypotheses.
Orders count actual permutations, masses count actual subspaces. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Distance31
open Sharp32 Pad31 Finset
noncomputable section

open scoped Classical in
theorem profile (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    countAt31 C 12 = 310 ∧ countAt31 C 16 = 527 ∧ countAt31 C 20 = 186 ∧
    (∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) ∧
    (∀ i j : Fin 31, i ≠ j → ∃ x : C, x.val i ≠ x.val j) := by
  have a := Base31.forced C hd hk
  obtain ⟨f,g,h⟩ := spectrum C a hk
  exact ⟨f,g,h,full_support C a hk,distinct_positions C a hk⟩

theorem parent_iff (C D : Space 31)
    (hc : far C) (kc : Module.finrank (ZMod 2) C = 10)
    (hd : far D) (kd : Module.finrank (ZMod 2) D = 10) :
    Equivalent31 C D ↔ Equivalent (extension (pad C)) (extension (pad D)) :=
  parent_criterion C D (Base31.forced C hc kc) kc (Base31.forced D hd kd) kd

open scoped Classical in
theorem symmetry (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    order31 C = 155 ∧
    ∃ p : Equiv.Perm (Fin 31),
      (∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C) ∧
      orderOf p = 31 ∧ p.IsCycle ∧
      ∀ i j : Fin 31, ∃ k : ℕ, k < 31 ∧ (p ^ k) i = j := by
  have t := Base31.forced C hd hk
  exact ⟨automorphisms C t hk, transitive_cycle C t hk⟩

theorem cyclic_classes :
    ∃ R : Fin 2 → Space 31,
      (∀ i, far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ Cyclic31 (R i)) ∧
      (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, far C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent31 C (R i) := by
  obtain ⟨R,s,sep,cov⟩ := two_cyclic_classes
  exact ⟨R,fun i => ⟨allowed_far (s i).1,(s i).2⟩,sep,
    fun C h k => cov C (Base31.forced C h k) k⟩

theorem labelled_per_class (C : Space 31) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {D : Space 31 // Equivalent31 C D} * 155 = Nat.factorial 31 :=
  class_count C (Base31.forced C hd hk) hk

theorem labelled_count :
    Nat.card {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10} * 155 =
      2 * Nat.factorial 31 := by
  have eq : (fun C : Space 31 => far C ∧ Module.finrank (ZMod 2) C = 10) =
      (fun C : Space 31 => Allowed31 C ∧ Module.finrank (ZMod 2) C = 10) := by
    funext C
    exact propext ⟨fun h => ⟨Base31.forced C h.1 h.2,h.2⟩,
      fun h => ⟨allowed_far h.1,h.2⟩⟩
  rw [eq]
  exact Pad31.labelled_count

open scoped Classical in
theorem outer_distances (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (y : Word) (hy : ∀ x : C, 11 ≤ wt (x.val + y)) :
    neighbours C y 11 = 186 ∧ neighbours C y 15 = 527 ∧
      neighbours C y 19 = 310 ∧ neighbours C y 31 = 1 := by
  obtain ⟨hz,a,b,c⟩ := (outer_layer hd hk y).mp hy
  refine ⟨a,b,c,(neighbours_anti y hz 31 (by decide)).trans ?_⟩
  let : Fintype C := Fintype.ofFinite _
  have e : univ.filter (fun x : C => wt x.val = 0) = {0} := by
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · intro h
      by_contra hx
      have := hd x hx
      omega
    · rintro rfl
      simp [wt]
  change (univ.filter fun x : C => wt x.val = 0).card = 1
  rw [e,card_singleton]

end
end LeanPool.ShortBinaryCodes.General.Distance31
