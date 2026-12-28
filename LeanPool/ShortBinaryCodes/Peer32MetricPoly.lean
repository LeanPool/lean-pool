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

public import LeanPool.ShortBinaryCodes.Peer32MetricFast

/-! Inverting five rows of the linearized polynomial on the power basis. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- A field coefficient encoded by its exponent, with an extra symbol for zero. -/
abbrev C := Option X

/-- Decode the coefficient as a five-bit coordinate. -/
def code : C → I
  | none => 0
  | some a => Sep32.orbit a

theorem code_inj {u v : C} (e : code u = code v) : u = v := by
  let pre : I → C :=
    ![none, some 0, some 1, some 18, some 2, some 5, some 19, some 11,
      some 3, some 29, some 6, some 27, some 20, some 8, some 12, some 23,
      some 4, some 10, some 30, some 17, some 7, some 22, some 28, some 26,
      some 21, some 25, some 9, some 16, some 13, some 14, some 24, some 15]
  have left (z : C) : pre (code z) = z := by
    cases z with
    | none => rfl
    | some k => revert k; unfold pre; decide +kernel
  exact (left u).symm.trans ((congrArg pre e).trans (left v))

/-- A Frobenius monomial, allowing the zero coefficient. -/
def mon (i : Y) (a : C) : I → I :=
  match a with
  | none => fun _ => 0
  | some b => h b i

/-- Five values suffice because 1, 2, 4, 8, 16 are a binary basis. -/
def columns (j : Y) : I := ![1,2,4,8,16] j

/-- Exponents in the matrix reading coefficients from basis images. -/
def readMatrix : Y → Y → X :=
  ![![26,25,29,28,27],![21,19,27,25,23],![11,7,23,19,15],![22,14,15,7,30],![13,28,30,14,29]]

/-- Recover one coefficient from the images of the basis vectors. -/
def decode (i : Y) (g : I → I) : I :=
  let x := fun j => h (readMatrix i j) 0 (g (columns j))
  x 0 ^^^ x 1 ^^^ x 2 ^^^ x 3 ^^^ x 4

/-- Pointwise addition of coordinate maps over the binary field. -/
def add (g f : I → I) : I → I := fun x => g x ^^^ f x

/-- Evaluate the sum of the five Frobenius monomials. -/
def poly (c : Y → C) : I → I :=
  add (add (add (add (mon 0 (c 0)) (mon 1 (c 1))) (mon 2 (c 2))) (mon 3 (c 3))) (mon 4 (c 4))

private theorem merge (a b c d : I) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Fin.ext
  simp only [Fin.xor_val_of_two_pow (w := 5)]
  rw [Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc b c d,Nat.xor_comm b c,Nat.xor_assoc]

private theorem batch (p q : Y → I) :
    (p 0 ^^^ q 0) ^^^ (p 1 ^^^ q 1) ^^^ (p 2 ^^^ q 2) ^^^ (p 3 ^^^ q 3) ^^^
    (p 4 ^^^ q 4) = (p 0 ^^^ p 1 ^^^ p 2 ^^^ p 3 ^^^ p 4) ^^^
      (q 0 ^^^ q 1 ^^^ q 2 ^^^ q 3 ^^^ q 4) := by
  rw [merge (p 0) (q 0) (p 1) (q 1),
    merge (p 0 ^^^ p 1) (q 0 ^^^ q 1) (p 2) (q 2),
    merge (p 0 ^^^ p 1 ^^^ p 2) (q 0 ^^^ q 1 ^^^ q 2) (p 3) (q 3),
    merge (p 0 ^^^ p 1 ^^^ p 2 ^^^ p 3) (q 0 ^^^ q 1 ^^^ q 2 ^^^ q 3) (p 4) (q 4)]

theorem decode_add (i : Y) (g f : I → I) :
    decode i (add g f) = decode i g ^^^ decode i f := by
  simp only [decode,add,h_xor]
  exact batch (fun j => h (readMatrix i j) 0 (g (columns j)))
    (fun j => h (readMatrix i j) 0 (f (columns j)))

theorem h_commute (a b : X) (i : Y) (x : I) :
    h b 0 (h a i x) = h a 0 (h b i x) := by
  change (h b 0 * h a i) x = (h a 0 * h b i) x
  rw [h_mul,h_mul,show doublePower 0 = 1 from rfl,one_mul,one_mul,add_comm b a]

theorem decode_mon (i j : Y) (x : C) :
    decode i (mon j x) = if i = j then code x else 0 := by
  cases x with
  | none => simp only [decode,mon,h_zero,code]; split <;> rfl
  | some a =>
    have basic : ∀ i j : Y, decode i (mon j (some 0)) =
        if i = j then code (some 0) else 0 := by
      suffices ∀ i j : Y, (let x := fun k => fast (readMatrix i k) 0 (fast 0 j (columns k));
                         x 0 ^^^ x 1 ^^^ x 2 ^^^ x 3 ^^^ x 4)
                      = if i = j then code (some 0) else 0 by
        simpa only [decode,mon,fast_correct] using this
      decide +kernel
    have step (b : X) (x : I) : h b 0 (h a j x) = h a 0 (h b 0 (h 0 j x)) := by
      rw [h_commute a b j]
      change h a 0 (h b j x) = h a 0 ((h b 0 * h 0 j) x)
      rw [h_mul,mul_zero,add_zero,zero_add]
    have factor : decode i (mon j (some a)) = h a 0 (decode i (mon j (some 0))) := by
      simp only [decode,mon,step,h_xor]
    rw [factor,basic]
    split
    · change h a 0 (Sep32.orbit 0) = Sep32.orbit a
      rw [h_orbit,mul_zero,add_zero]
    · exact h_zero _ _

/-- Apply semilinear maps before and after a coordinate map. -/
def sandwich (a : X) (b : Y) (f : I → I) (u : X) (v : Y) : I → I :=
  fun x => h a b (f (h u v x))

/-- Change of coefficient exponent under the two semilinear actions. -/
def changeExp (a : X) (b : Y) (u : X) (i : Y) (c : C) : C :=
  c.map (fun z => a + doublePower b*z + doublePower (b+i)*u)

theorem sandwich_add (a : X) (b : Y) (f g : I → I) (u : X) (v : Y) :
    sandwich a b (add f g) u v = add (sandwich a b f u v) (sandwich a b g u v) := by
  funext x
  exact h_xor _ _ _ _

theorem sandwich_mon (a : X) (b : Y) (i : Y) (y : C) (u : X) (v : Y) :
    sandwich a b (mon i y) u v = mon (b+i+v) (changeExp a b u i y) := by
  cases y with
  | none =>
    funext x
    exact h_zero _ _
  | some z =>
    funext x
    change ((h a b * h z i) * h u v) x = _
    rw [h_mul,h_mul]
    rfl

theorem decode_sandwich (a : X) (b : Y) (c : Y → C) (u : X) (v : Y) (i : Y) :
    decode (b+i+v) (sandwich a b (poly c) u v) = code (changeExp a b u i (c i)) := by
  simp only [poly,sandwich_add,decode_add,sandwich_mon,decode_mon,
    add_right_cancel_iff,add_left_cancel_iff]
  have e : ∀ i : Y, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +kernel
  have z : ∀ x : I, x ^^^ 0 = x := by decide +kernel
  have y : ∀ x : I, 0 ^^^ x = x := by decide +kernel
  rcases e i with rfl|rfl|rfl|rfl|rfl <;> simp [z,y]

theorem decode_poly (c : Y → C) (i : Y) : decode i (poly c) = code (c i) := by
  have h := decode_sandwich 0 0 c 0 0 i
  have e : sandwich 0 0 (poly c) 0 0 = poly c := by
    funext x
    simp [sandwich,h_one]
  rw [e,zero_add,add_zero] at h
  have v : changeExp 0 0 0 i (c i) = c i := by
    cases c i <;> simp [changeExp,show doublePower 0 = 1 from rfl]
  rwa [v] at h

theorem coefficients {c d : Y → C} {a u : X} {b v : Y}
    (e : poly d = sandwich a b (poly c) u v) (i : Y) :
    d (b+i+v) = changeExp a b u i (c i) := by
  apply code_inj
  rw [← decode_poly,e,decode_sandwich]

theorem not_h (c : Y → C) (r : c 0 = some 0) (s : c 1 = some 0)
    (a : X) (i : Y) : poly c ≠ ⇑(h a i) := by
  intro eq
  change poly c = mon i (some a) at eq
  have v := decode_poly c 0
  have w := decode_poly c 1
  rw [eq,decode_mon,r] at v
  rw [eq,decode_mon,s] at w
  have ne : code (some 0) ≠ 0 := by decide +kernel
  by_cases hi : 0 = i
  · subst i
    rw [ite_eq_right (by decide : (1 : Y) ≠ 0)] at w
    exact ne w.symm
  · rw [ite_eq_right hi] at v
    exact ne v.symm

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
