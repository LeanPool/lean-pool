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

public import LeanPool.Distance42.Dimension42
import Mathlib.FieldTheory.Finiteness

/-!
# A high word and a word of weight 28 in a binary length-42 code

Whenever the minimum distance is at least 20, a word of weight 32 to 39
forces dimension at most six. Weights 33 to 35 force dimension at most five.
With a word of weight 28 present, all weights are at most 36 and at most
one word has weight at least 32. Coordinate forms may vanish or repeat.
-/

@[expose] public section
namespace HeavyUpper
open Finset FlatMoments FlatGap.HighSupport
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

section
variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

private theorem bit_double : ∀ b : ZMod 2, b + b = 0 := by decide

open scoped Classical in
/-- Choose one coordinate on the support of u and n off its support. -/
private theorem positions (u : V) (hu : 0 < weight i u)
    (n : ℕ) (hn : weight i u + n ≤ 42) :
    ∃ s : Fin 42, i s u ≠ 0 ∧
      ∃ S : Finset (Fin 42), S.card = n ∧ ∀ r ∈ S, i r u = 0 := by
  obtain ⟨s,hs⟩ := card_pos.mp hu
  refine ⟨s,(mem_filter.mp hs).2,?_⟩
  let T := univ.filter fun j => i j u = 0
  have total := card_filter_add_card_filter_not (s := univ) (fun j => i j u = 0)
  rw [card_univ,Fintype.card_fin] at total
  change T.card + weight i u = 42 at total
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show n ≤ T.card by omega)
  exact ⟨S,size,fun r hr => (mem_filter.mp (sub hr)).2⟩

open scoped Classical in
/-- If two distinct messages agree at a coordinate in the support of u,
their sum and its translate by u are both nonzero. -/
private theorem agreement (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (s : Fin 42) (hs : i s u ≠ 0)
    (v w : V) (ne : v ≠ w) (tag : i s v = i s w) :
    weight i u + 2 * (zeros i u (v+w)).card ≤ 44 := by
  have first := hw (v+w) (fun h => ne (eq_of_add_zero h))
  have second : 20 ≤ weight i (v+w+u) := by
    apply hw
    intro h
    have bad := congrArg (i s) (eq_of_add_zero h)
    rw [map_add,tag,bit_double] at bad
    exact hs bad.symm
  have d := double i u (v+w)
  omega

variable [Fintype V]

open scoped Classical in
/-- Record n residual bits and a bit on the support of u. -/
private theorem record (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 0 < weight i u) (n : ℕ) (hn : weight i u + n ≤ 42)
    (gap : 44 < weight i u + 2 * n) : Fintype.card V ≤ 2 * 2^n := by
  obtain ⟨s,hs,S,size,off⟩ := positions i u hu n hn
  let f (v : V) : ZMod 2 × (↥S → ZMod 2) := (i s v,fun t => i t.val v)
  have inj : Function.Injective f := by
    intro v w eq
    by_contra ne
    have lim := agreement i hw u s hs v w ne (congrArg Prod.fst eq)
    have sub : S ⊆ zeros i u (v+w) := by
      intro r hr
      have er : i r v = i r w := congrFun (congrArg Prod.snd eq) ⟨r,hr⟩
      refine mem_filter.mpr ⟨mem_univ _,off r hr,?_⟩
      rw [map_add,er,bit_double]
    have := card_le_card sub
    omega
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card,size] at bound
  exact bound

open scoped Classical in
/-- Pack radius-one balls in n chosen residual coordinates and keep one
extra bit on the support. The support index s also labels the no-error case. -/
private theorem balls (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 0 < weight i u) (n : ℕ) (hn : weight i u + n ≤ 42)
    (gap : 48 < weight i u + 2 * n) : Fintype.card V * (n+1) ≤ 2 * 2^n := by
  obtain ⟨s,hs,S,size,off⟩ := positions i u hu n hn
  have out : s ∉ S := fun h => hs (off s h)
  let A := insert s S
  have sizeA : A.card = n+1 := by rw [show A = insert s S from rfl,card_insert_of_notMem out,size]
  let f (p : V × ↥A) : ZMod 2 × (↥S → ZMod 2) :=
    (i s p.1,fun t => i t.val p.1 + (if t.val = p.2.val then 1 else 0))
  have inj : Function.Injective f := by
    rintro ⟨v,j⟩ ⟨w,k⟩ eq
    have row (r : Fin 42) (hr : r ∈ S) :
        i r v + (if r = j.val then 1 else 0) =
        i r w + (if r = k.val then 1 else 0) :=
      congrFun (congrArg Prod.snd eq) ⟨r,hr⟩
    have same : v = w := by
      by_contra ne
      let Z := zeros i u (v+w)
      have lim : weight i u + 2 * Z.card ≤ 44 :=
        agreement i hw u s hs v w ne (congrArg Prod.fst eq)
      have sub : S ⊆ insert j.val (insert k.val Z) := by
        intro r hr
        simp only [mem_insert]
        by_cases hj : r = j.val
        · exact Or.inl hj
        by_cases hk : r = k.val
        · exact Or.inr (Or.inl hk)
        have er : i r v = i r w := by simpa [hj,hk] using row r hr
        refine Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,off r hr,?_⟩))
        rw [map_add,er,bit_double]
      have h0 := card_le_card sub
      have h1 := card_insert_le j.val (insert k.val Z)
      have h2 := card_insert_le k.val Z
      omega
    subst w
    have marker : j = k := by
      apply Subtype.ext
      by_contra ne
      rcases mem_insert.mp j.property with hj|hj
      · rcases mem_insert.mp k.property with hk|hk
        · exact ne (hj.trans hk.symm)
        exact ne (show k.val = j.val by simpa using row _ hk).symm
      exact ne (by simpa using row _ hj)
    rw [marker]
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_coe,ZMod.card,sizeA,size] at bound
  exact bound
end

open scoped Classical in
private theorem rank_le [Fintype V] (k : ℕ) (bound : Fintype.card V < 2 ^ (k + 1)) :
    Module.finrank (ZMod 2) V ≤ k := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at bound
  by_contra! bad
  exact (not_le_of_gt bound) (Nat.pow_le_pow_right (by decide) bad)

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

section
variable [Finite V]

open scoped Classical in
/-- A high word of weight 33, 34 or 35 forces dimension at most five.
No weight-28 word is needed. -/
theorem middle_finrank (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (lo : 33 ≤ weight i u) (hi : weight i u ≤ 35) :
    Module.finrank (ZMod 2) V ≤ 5 := by
  let : Fintype V := Fintype.ofFinite V
  apply rank_le
  by_cases h : weight i u ≤ 34
  · have := balls i hw u (by omega) 8 (by omega) (by omega)
    omega
  have := balls i hw u (by omega) 7 (by omega) (by omega)
  omega

open scoped Classical in
/-- A residual bit string of length four suffices at weights 37 and 38. -/
theorem upper_finrank (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (lo : 37 ≤ weight i u) (hi : weight i u ≤ 39) :
    Module.finrank (ZMod 2) V ≤ 5 := by
  let : Fintype V := Fintype.ofFinite V
  apply rank_le
  by_cases h : weight i u ≤ 38
  · have := record i hw u (by omega) 4 (by omega) (by omega)
    omega
  have := record i hw u (by omega) 3 (by omega) (by omega)
  omega

open scoped Classical in
/-- The bound applies throughout the whole interval from 32 to 39. -/
theorem interval_finrank (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (lo : 32 ≤ weight i u) (hi : weight i u ≤ 39) :
    Module.finrank (ZMod 2) V ≤ 6 := by
  let : Fintype V := Fintype.ofFinite V
  by_cases h32 : weight i u = 32
  · apply rank_le
    have := Residual42.packing i hw u h32
    omega
  by_cases h35 : weight i u ≤ 35
  · exact (middle_finrank i hw u (by omega) h35).trans (by decide)
  by_cases h36 : weight i u = 36
  · apply rank_le
    have := record i hw u (by omega) 5 (by omega) (by omega)
    omega
  exact (upper_finrank i hw u (by omega) hi).trans (by decide)

end

variable [Fintype V]

open scoped Classical in
/-- If any message has weight 28 then all messages have weight at most 36. -/
theorem weight_cap (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (hp : 0 < count i 28) (u : V) : weight i u ≤ 36 := by
  obtain ⟨y,hy⟩ := card_pos.mp hp
  have wy : weight i y = 28 := (mem_filter.mp hy).2
  by_cases h : y + u = 0
  · rw [eq_of_add_zero h] at wy
    omega
  have := hw (y+u) h
  have d := double i u y
  omega

open scoped Classical in
/-- One weight-28 message and a message of weight at least 32 suffice
to force dimension at most six. -/
theorem positive_finrank (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u) (hp : 0 < count i 28) :
    Module.finrank (ZMod 2) V ≤ 6 :=
  interval_finrank i hw u hu ((weight_cap i hw hp u).trans (by decide))

open scoped Classical in
omit [Fintype V] in
/-- If there are two distinct high words then each has weight 32,
their sum has weight 20 and all other words have weight at most 24. -/
theorem two_heavy (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u v : V) (hu : 32 ≤ weight i u) (hv : 32 ≤ weight i v) (ne : u ≠ v) :
    weight i u = 32 ∧ weight i v = 32 ∧ weight i (u+v) = 20 ∧
      ∀ y : V, y ≠ u → y ≠ v → weight i y ≤ 24 := by
  have uv := hw (u+v) (fun h => ne (eq_of_add_zero h))
  have d := double i u v
  rw [add_comm v u] at d
  refine ⟨by omega,by omega,by omega,?_⟩
  intro y yu yv
  by_cases sum : y = u+v
  · rw [sum]
    omega
  have a := hw (y+u) (fun h => yu (eq_of_add_zero h))
  have b := hw (y+v) (fun h => yv (eq_of_add_zero h))
  have c : 20 ≤ weight i (y+v+u) := by
    apply hw
    rw [add_assoc,add_comm v u]
    exact fun h => sum (eq_of_add_zero h)
  have e := double i u y
  have t := triple i u y v
  omega

open scoped Classical in
/-- The presence of a weight-28 word makes a word of weight at least 32
unique whenever it exists. -/
theorem unique_high (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (hp : 0 < count i 28) (u v : V) (hu : 32 ≤ weight i u) (hv : 32 ≤ weight i v) :
    u = v := by
  obtain ⟨y,hy⟩ := card_pos.mp hp
  have wy : weight i y = 28 := (mem_filter.mp hy).2
  by_contra ne
  have rest := (two_heavy i hw u v hu hv ne).2.2.2
  have yu : y ≠ u := fun e => by rw [e] at wy; omega
  have yv : y ≠ v := fun e => by rw [e] at wy; omega
  have := rest y yu yv
  omega

end
end HeavyUpper
