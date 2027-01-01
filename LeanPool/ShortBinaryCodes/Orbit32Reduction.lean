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

public import LeanPool.ShortBinaryCodes.Orbit32Span
import Mathlib.Tactic.FinCases

/-! Five translations eliminate the low coordinates of the parameter.
One permutation is then enough to move between all nonzero high blocks. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
noncomputable section

/-- Embed one of the first five indices in the ten-bit parameter. -/
def low (k : Fin 5) : Fin 10 := ⟨k.val, by omega⟩

open scoped Classical in
/-- A translation of one of the five input bits induces a shear on the
ten-bit column space and then adds a constant column. -/
def shear (m : Fin 5 → Fin 5 → B) : Point →ₗ[B] Point where
  toFun x j := if h : j.val < 5 then x j else
    let i : Fin 5 := ⟨j.val-5, by omega⟩
    x j + m i 0 * x 0 + m i 1 * x 1 + m i 2 * x 2 + m i 3 * x 3 + m i 4 * x 4
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · simp only [mul_add]
      ac_rfl
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp only [mul_add, mul_left_comm]

theorem shear_low (m : Fin 5 → Fin 5 → B) (t : Point) (k : Fin 5) :
    shear m t (low k) = t (low k) := by
  simp [shear,low]

open scoped Classical in
/-- Each low bit can be toggled independently up to equivalence of the shifted codes. -/
def Translations (r : Rows) : Prop :=
  ∀ (i : Fin 5) (t : Point), ∃ u : Point,
    Equivalent (shifted r t) (shifted r u) ∧
    ∀ k : Fin 5, u (low k) = t (low k) + if i = k then 1 else 0

open scoped Classical in
theorem translations_of_shears (r : Rows) (hr : Good r)
    (p : Fin 5 → Equiv.Perm (Fin 32)) (m : Fin 5 → Fin 5 → Fin 5 → B)
    (b : Fin 5 → Point)
    (h : ∀ i j, column r (p i j) = shear (m i) (column r j) + b i)
    (hb : ∀ i k, b i (low k) = if i = k then 1 else 0) : Translations r := by
  intro i t
  refine ⟨_, affine_step r hr (p i) (shear (m i)) (b i) (h i) t, ?_⟩
  intro k
  rw [Pi.add_apply, shear_low, hb]

open scoped Classical in
theorem clear_low (r : Rows) (hs : Translations r) (t : Point) :
    ∃ u : Point, Equivalent (shifted r t) (shifted r u) ∧ ∀ k : Fin 5, u (low k) = 0 := by
  have loop (n : ℕ) (hn : n ≤ 5) :
      ∃ u : Point, Equivalent (shifted r t) (shifted r u) ∧
        ∀ k : Fin 5, k.val < n → u (low k) = 0 := by
    induction n with
    | zero => exact ⟨t, Equivalent.refl _, fun k hk => by omega⟩
    | succ n ih =>
      obtain ⟨v,hv,hz⟩ := ih (by omega)
      let i : Fin 5 := ⟨n,by omega⟩
      have hi : i.val = n := rfl
      rcases (show ∀ a : B, a = 0 ∨ a = 1 by decide) (v (low i)) with a|a
      · refine ⟨v,hv,fun k hk => ?_⟩
        by_cases e : i = k
        · exact e ▸ a
        · exact hz k (by omega)
      · obtain ⟨u,hu,step⟩ := hs i v
        refine ⟨u,hv.trans hu,fun k hk => ?_⟩
        rw [step]
        by_cases e : i = k
        · rw [ite_eq_left e, ← e, a]; decide
        · rw [ite_eq_right e,add_zero]
          exact hz k (by omega)
  obtain ⟨u,hu,hz⟩ := loop 5 le_rfl
  exact ⟨u,hu,fun k => hz k k.isLt⟩

/-- Every nonzero parameter with zero low bits gives a code equivalent to the one at highOne. -/
def HighOrbit (r : Rows) : Prop :=
  ∀ u : Point, (∀ k : Fin 5, u (low k) = 0) →
    u = 0 ∨ Equivalent (shifted r highOne) (shifted r u)

theorem high_of_cycle (r : Rows) (hr : Good r) (p : Equiv.Perm (Fin 32))
    (L : Point →ₗ[B] Point) (path : Fin 31 → Point)
    (h : ∀ j, column r (p j) = L (column r j))
    (start : path 0 = highOne) (step : ∀ k : Fin 30, L (path k.castSucc) = path k.succ)
    (cover : ∀ a b c d e : B, (![0, 0, 0, 0, 0, a, b, c, d, e] : Point) = 0 ∨
      ∃ i, (![0, 0, 0, 0, 0, a, b, c, d, e] : Point) = path i) : HighOrbit r := by
  have orbit (k : Fin 31) : Equivalent (shifted r highOne) (shifted r (path k)) := by
    induction k using Fin.induction with
    | zero => rw [start]; exact Equivalent.refl _
    | succ i ih =>
      have e := affine_step r hr p L 0 (fun j => (h j).trans (add_zero _).symm) (path i.castSucc)
      rw [add_zero,step] at e
      exact ih.trans e
  intro u hu
  have shape : u = ![0,0,0,0,0,u 5,u 6,u 7,u 8,u 9] := by
    have a : u 0 = 0 := hu 0
    have b : u 1 = 0 := hu 1
    have c : u 2 = 0 := hu 2
    have d : u 3 = 0 := hu 3
    have e : u 4 = 0 := hu 4
    funext j
    fin_cases j <;> simp [a,b,c,d,e]
  rcases cover (u 5) (u 6) (u 7) (u 8) (u 9) with a|⟨i,a⟩
  · exact Or.inl (shape.trans a)
  · right
    rw [shape.trans a]
    exact orbit i

theorem shifted_zero_iff (r : Rows) (t : Point) (j : Fin 32) :
    (∀ x : shifted r t, x.val j = 0) ↔ t = column r j := by
  constructor
  · intro h
    funext i
    have e : row r t i j = 0 := h ⟨_,row_mem r t i⟩
    rw [row_value, Pi.add_apply, (show ∀ a b : B, a+b=0 ↔ a=b by decide)] at e
    exact e.symm
  · rintro rfl x
    let proj : Output →ₗ[B] B := LinearMap.proj j
    have sub : shifted r (column r j) ≤ LinearMap.ker proj := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change row r (column r j) i j = 0
      rw [row_value,Pi.add_apply]
      exact (show ∀ a : B, a+a=0 by decide) _
    exact sub x.property

open scoped Classical in
/-- The parent, orbit and column conditions needed to distinguish and classify the complements. -/
def Complete (r : Rows) : Prop :=
  Good r ∧ Translations r ∧ HighOrbit r ∧ column r 0 = 0 ∧ ∀ j, column r j ≠ highOne

open scoped Classical in
theorem representatives (r : Rows) (hc : Complete r) :
    (IsComplement (parent r) (shifted r 0) ∧ zeros (shifted r 0) = 1) ∧
    (IsComplement (parent r) (shifted r highOne) ∧ zeros (shifted r highOne) = 0) := by
  obtain ⟨hr,_,_,hz,hn⟩ := hc
  have nonzero := shifted_spec r hr 0
  have pos := (zeros_pos_iff _).mpr ⟨0,(shifted_zero_iff r 0 0).mpr hz.symm⟩
  have le := zeros_le_one _ nonzero.1 nonzero.2
  refine ⟨⟨shifted_complement r hr _, by omega⟩, shifted_complement r hr _, ?_⟩
  by_contra he
  obtain ⟨j,hj⟩ := (zeros_pos_iff _).mp (Nat.pos_of_ne_zero he)
  exact hn j ((shifted_zero_iff r _ j).mp hj).symm

open scoped Classical in
theorem normalize (r : Rows) (hc : Complete r) (E : Space 32) (he : IsComplement (parent r) E) :
    Equivalent E (shifted r (if zeros E = 1 then 0 else highOne)) := by
  obtain ⟨⟨_,h0⟩,_,h1⟩ := representatives r hc
  obtain ⟨t,rfl⟩ := complement_parameter r hc.1 E he
  obtain ⟨u,e,hu⟩ := clear_low r hc.2.1 t
  rcases hc.2.2.1 u hu with h|h
  · subst u
    rw [ite_eq_left (e.zeros.trans h0)]
    exact e
  · have heq := e.trans h.symm
    rw [ite_eq_right (show zeros (shifted r t) ≠ 1 by rw [heq.zeros,h1]; decide)]
    exact heq

theorem same_orbit (r : Rows) (hc : Complete r) (E E' : Space 32)
    (he : IsComplement (parent r) E) (he' : IsComplement (parent r) E') :
    Equivalent E E' ↔ zeros E = zeros E' := by
  refine ⟨fun h => h.zeros, fun h => ?_⟩
  have a := normalize r hc E he
  rw [h] at a
  exact a.trans (normalize r hc E' he').symm

end
end LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
