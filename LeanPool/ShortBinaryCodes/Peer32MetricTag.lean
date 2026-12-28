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

public import LeanPool.ShortBinaryCodes.Peer32MetricPoly

/-! A small invariant for distinguishing semilinear double cosets and bounding their stabilizers. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Five-bit code for a coefficient, with 31 reserved for zero. -/
def digit : C → ℕ
  | none => 31
  | some x => x.val

/-- Pack the last three coefficients as a single integer. -/
def tag (c : Y → C) := 1024 * digit (c 2) + 32 * digit (c 3) + digit (c 4)

/-- The first two coefficients, if present, can both be made equal to one by
scaling the input and output. The exponent correction at index j is linear
in the two original exponents with weights determined by 2^j. -/
def norm (c : Y → C) (r b : Y) : ℕ :=
  match c r, c (r+1) with
  | some x, some y =>
      tag (fun j => (c (r+j)).map
        (fun w => doublePower b*(w-x+(doublePower j - 1)*(x-y))))
  | _,_ => 32768

/-- Minimality of the tag after normalization, with a condition on ties. -/
def stable (c : Y → C) (full : Bool) :=
  ∀ r b : Y, tag c < norm c r b ∨
    (tag c = norm c r b ∧ (full = true ∨ r+b = 0 → b = 0 ∧ r = 0))

instance (c : Y → C) (full : Bool) : Decidable (stable c full) := by
  unfold stable
  infer_instance

/-- Two normalized leading coefficients together with the tag condition. -/
structure Good (c : Y → C) (full : Bool) : Prop where
  zero : c 0 = some 0
  one : c 1 = some 0
  regular : stable c full

variable {a u : X} {b v : Y} {c d : Y → C} {f g : Bool}

theorem tag_of_sandwich (e : poly d = sandwich a b (poly c) u v)
    (hd : Good d g) (r : Y) (hr : b + r + v = 0) :
    tag d = norm c r b := by
  have coeff (i : Y) :
      d i = changeExp a b u (r+i) (c (r+i)) := by
    have eq : b + (r+i) + v = i := by
      rw [← add_assoc,add_assoc (b+r),add_comm i v,← add_assoc,hr,zero_add]
    exact (congrArg d eq.symm).trans (coefficients e (r+i))
  have first := coeff 0
  have second := coeff 1
  rw [hd.zero,add_zero] at first
  rw [hd.one] at second
  obtain ⟨x,hx⟩ : ∃ x, c r = some x := by
    cases h : c r with
    | none => rw [h] at first; contradiction
    | some x => exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, c (r+1) = some y := by
    cases h : c (r+1) with
    | none => rw [h] at second; contradiction
    | some y => exact ⟨y,rfl⟩
  rw [hx] at first
  rw [hy] at second
  have p : a + doublePower b*x + doublePower (b+r)*u = 0 := Option.some.inj first.symm
  have q : a + doublePower b*y + doublePower (b+(r+1))*u = 0 := Option.some.inj second.symm
  rw [← add_assoc b,power_add (b+r),show doublePower 1 = 2 from rfl] at q
  have U : doublePower (b+r)*u = doublePower b * (x-y) := by
    calc
      _ = doublePower b * (x-y) + (a + doublePower b*y + doublePower (b+r)*2*u) -
          (a+doublePower b*x + doublePower (b+r)*u) := by ring
      _ = _ := by rw [p,q,add_zero,sub_zero]
  have A : a = -(doublePower b * x) - doublePower (b+r)*u := by
    calc
      _ = -(doublePower b * x) - doublePower (b+r)*u +
          (a+doublePower b*x+doublePower (b+r)*u) := by ring
      _ = _ := by rw [p,add_zero]
  unfold norm
  rw [hx,hy]
  apply congrArg tag
  funext j
  rw [coeff j]
  cases c (r+j) with
  | none => rfl
  | some w =>
    change some (a + doublePower b*w + doublePower (b+(r+j))*u) = some _
    rw [← add_assoc b,power_add (b+r),mul_assoc,mul_comm (doublePower j),
      ← mul_assoc _ u,A,U]
    congr 1
    ring

theorem tag_lower (hc : Good c f) (hd : Good d g)
    (e : poly d = sandwich a b (poly c) u v) :
    tag c ≤ tag d ∧
      (tag c = tag d → f = true ∨ v = 0 → b=0 ∧ v=0) := by
  let r := -(b+v)
  have hr : b+r+v=0 := by
    dsimp [r]
    rw [add_comm b,add_assoc,neg_add_cancel]
  have hs := hc.regular r b
  rw [← tag_of_sandwich e hd r hr] at hs
  rcases hs with lt|⟨eq,rigid⟩
  · exact ⟨lt.le,fun e => (lt.ne e).elim⟩
  refine ⟨eq.le,fun _ h => ?_⟩
  have t : f = true ∨ r+b=0 := by
    rcases h with s|s
    · exact .inl s
    · right; rw [add_comm]; rwa [s,add_zero] at hr
  obtain ⟨ib,ir⟩ := rigid t
  exact ⟨ib,by rwa [ib,ir,zero_add,zero_add] at hr⟩

theorem scale_unique (hc : Good c f) (hd : Good d g)
    (e : poly d = sandwich a 0 (poly c) u 0) : u = 0 := by
  have k := coefficients e 0
  have l := coefficients e 1
  rw [zero_add,add_zero,hd.zero,hc.zero] at k
  rw [zero_add,add_zero,hd.one,hc.one] at l
  have p : a + 1 * 0 + 1*u = 0 := Option.some.inj k.symm
  have q : a + 1 * 0 + 2*u = 0 := Option.some.inj l.symm
  calc
    _ = (a + 1 * 0 + 2*u) - (a + 1 * 0 + 1*u) := by ring
    _ = 0 := by rw [q,p,sub_self]

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
