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

public import LeanPool.ShortBinaryCodes.Mark32Bits
public import LeanPool.ShortBinaryCodes.Odd32Test

/-! A subcode given by a binary five-dimensional table and a second coset.
The test proves additivity, injectivity, frequencies, and the exact rank of
the span of the words of weight twelve. It transports along a weight-preserving
map, allowing the fixed zero coordinate to be removed. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min31
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load pop xor_add pop_eq addTable digits_add)
noncomputable section

open scoped Classical in
/-- The witness is given on the original positions of the ambient code. -/
def SixExample {n : ℕ} (D : Space n) : Prop :=
  ∃ C : Space n, C ≤ D ∧ Module.finrank B C = 6 ∧
    Nat.card {x : C // wt x.val = 12} = 21 ∧
    Nat.card {x : C // wt x.val = 16} = 25 ∧
    Nat.card {x : C // wt x.val = 20} = 17 ∧
    Module.finrank B (Submodule.span B {w | w ∈ C ∧ wt w = 12}) = 5 ∧
    Submodule.span B {w | w ∈ C ∧ wt w = 12} < C

namespace Witness

/-- The two cosets of a table of 32 words. -/
abbrev Slot := Bool × Fin 32

/-- Addition on a coset bit and the five table-index bits. -/
def merge (a b : Slot) : Slot := (a.1 ^^ b.1, Odd32.join a.2 b.2)

open scoped Classical in
/-- Read a packed row and add the coset representative when selected. -/
def mask (t u : ℕ) (a : Slot) : ℕ :=
  (if a.1 then u else 0) ^^^ load t a.2

open scoped Classical in
/-- Count slots of a prescribed weight. -/
def tally (t u k : ℕ) : ℕ := (univ.filter fun a : Slot => pop (mask t u a) = k).card

open scoped Classical in
/-- Checks for the subgroup, cosets, membership, nondegeneracy and enumerator. -/
structure Checks (D : Space 32) (t u : ℕ) : Prop where
  add : addTable t
  inside : ∀ a, digits (mask t u a) ∈ D
  zero : ∀ a, pop (mask t u a) = 0 → a = (false,0)
  hyper : ∀ a, pop (mask t u a) = 12 → a.1 = false
  twelve : tally t u 12 = 21
  sixteen : tally t u 16 = 25
  twenty : tally t u 20 = 17

private theorem merge_zero (a b : Slot) (h : merge a b = (false, 0)) : a = b := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext ((by decide : ∀ x y : Bool, (x ^^ y) = false → x=y) _ _ h₁)
    ((by decide +kernel : ∀ i j : Fin 32, Odd32.join i j = 0 → i=j) _ _ h₂)

open scoped Classical in
private theorem completed_add {t : ℕ} (h : addTable t) (u : ℕ) (a b : Slot) :
    digits (mask t u (merge a b)) = digits (mask t u a) + digits (mask t u b) := by
  have low : digits 0 = 0 := funext (by decide +kernel)
  have fold (x y : Bool) : digits (if x ^^ y then u else 0) =
      digits (if x then u else 0) + digits (if y then u else 0) := by
    cases x <;> cases y <;> simp [low,Class32.cancelFun]
  unfold mask
  rw [xor_add, xor_add, xor_add]
  change digits (if (a.1 ^^ b.1) then u else 0) + digits (load t (Odd32.join a.2 b.2)) = _
  rw [fold, digits_add h, add_add_add_comm]

variable {n : ℕ}

open scoped Classical in
/-- An addition-closed nonempty image as a binary linear space. -/
private def rangeCode {α : Type} (g : α → Fin n → B) (s : α)
    (h : ∀ x y, ∃ z, g z = g x + g y) : Space n :=
  have hz : (0 : Fin n → B) ∈ Set.range g := by
    obtain ⟨z,hz⟩ := h s s
    exact ⟨z,hz.trans (Class32.cancelFun _)⟩
  { carrier := Set.range g
    zero_mem' := hz
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact h x y
    smul_mem' := by
      intro c w hw
      rcases Class32.bit c with rfl|rfl
      · rw [zero_smul]
        exact hz
      · rw [one_smul]
        exact hw }

private theorem size_of (C : Space n) :
    Nat.card C = 2 ^ Module.finrank B C := by
  rw [Module.natCard_eq_pow_finrank (K := B), Nat.card_eq_fintype_card (α := B), ZMod.card]

open scoped Classical in
private theorem low_rank (C H : Space n) (hc : Nat.card {x : C // wt x.val = 12} = 21)
    (hH : Module.finrank B H = 5) (sub : ∀ w ∈ C, wt w = 12 → w ∈ H) :
    Module.finrank B (Submodule.span B {w | w ∈ C ∧ wt w = 12}) = 5 := by
  let S := Submodule.span B {w | w ∈ C ∧ wt w = 12}
  have le : S ≤ H := Submodule.span_le.mpr (fun w hw => sub w hw.1 hw.2)
  have upper := Submodule.finrank_mono le
  rw [hH] at upper
  let i : {x : C // wt x.val = 12} → S :=
    fun x => ⟨x.val.val, Submodule.subset_span ⟨x.val.property,x.property⟩⟩
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) e))
  have low := Nat.card_le_card_of_injective i hi
  rw [hc,size_of] at low
  change Module.finrank B S = 5
  by_contra bad
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Module.finrank B S ≤ 4 by omega)
  omega

open scoped Classical in
/-- Realize a numerical certificate after any linear map that preserves
the weights of the words in the specified 32-position code. -/
theorem realize {D : Space 32} {t u : ℕ} (h : Checks D t u)
    (E : Space n) (L : (Fin 32 → B) →ₗ[B] (Fin n → B))
    (inside : ∀ w ∈ D, L w ∈ E) (keep : ∀ w ∈ D, wt (L w) = wt w) : SixExample E := by
  let g (a : Slot) := L (digits (mask t u a))
  have weight (a : Slot) : wt (g a) = pop (mask t u a) :=
    (keep _ (h.inside a)).trans (pop_eq _).symm
  have add (a b : Slot) : g (merge a b) = g a + g b := by
    unfold g
    rw [completed_add h.add, map_add]
  have inj : Function.Injective g := by
    intro a b eq
    apply merge_zero
    apply h.zero
    rw [← weight, add, eq, Class32.cancelFun]
    simp [wt]
  let C := rangeCode g (false,0) (fun a b => ⟨merge a b,add a b⟩)
  let g₀ (i : Fin 32) := g (false,i)
  let H := rangeCode g₀ 0 (fun i j => ⟨Odd32.join i j,add (false,i) (false,j)⟩)
  let e : Slot ≃ C := Equiv.ofInjective g inj
  let d : Fin 32 ≃ H := Equiv.ofInjective g₀ (fun _ _ eq => congrArg Prod.snd (inj eq))
  have rankC : Module.finrank B C = 6 := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    change 2 ^ Module.finrank B C = 2 ^ (6 : ℕ)
    rw [← size_of, ← Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have rankH : Module.finrank B H = 5 := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    change 2 ^ Module.finrank B H = 2 ^ (5 : ℕ)
    rw [← size_of, ← Nat.card_congr d, Nat.card_eq_fintype_card]
    decide
  have count (k : ℕ) : Nat.card {x : C // wt x.val = k} = tally t u k := by
    have transfer : {a : Slot // pop (mask t u a) = k} ≃ {x : C // wt x.val = k} :=
      e.subtypeEquiv (fun a => by change _ ↔ wt (g a) = k; rw [weight])
    rw [← Nat.card_congr transfer, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have lows : ∀ w ∈ C, wt w = 12 → w ∈ H := by
    rintro _ ⟨⟨b,i⟩,rfl⟩ hw
    have bit : b = false := h.hyper (b,i) ((weight _).symm.trans hw)
    subst b
    exact ⟨i, rfl⟩
  have h12 := (count 12).trans h.twelve
  have rankS := low_rank C H h12 rankH lows
  refine ⟨C,?_,rankC,h12,(count 16).trans h.sixteen,(count 20).trans h.twenty,rankS,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact inside _ (h.inside a)
  · refine lt_of_le_of_ne (Submodule.span_le.mpr (fun _ hw => hw.1)) ?_
    intro eq
    rw [eq,rankC] at rankS
    omega

end Witness
end
end LeanPool.ShortBinaryCodes.General.Min31
