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

public import LeanPool.BinaryThreeWeight.Correlation
public import LeanPool.BinaryThreeWeight.ExcludeEight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A pair of invariant cubic signs with quadratic product cannot have the
combined weight bias required by the second moment. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Bias
open Finset

section
variable {G : Type*} [AddCommGroup G] [Fintype G] {g f : G → ℤ} {r : Equiv.Perm G}

open scoped Classical in
theorem Cubic.other (a : Cubic g r) (hc : Fintype.card G = 256) (small : plus g ≤ 82)
    (quad : IsQuad (fun x => g x * f x)) :
    (16 : ℤ) ∣ (∑ x, g x) + ∑ x, f x := by
  have n := a.gap hc small
  let H := a.positiveGroup hc n
  have hcard : Fintype.card H = 64 := by
    rw [Fintype.card_subtype (fun x => x ∈ H)]
    have s : (univ.filter fun x => x ∈ H) = univ.filter fun x => g x = 1 := by
      ext x; simp only [mem_filter]; rfl
    rw [s]
    unfold plus at n
    omega
  have z := quad.square_dvd
  rw [hc] at z
  have div : (16 : ℤ) ∣ ∑ x, g x * f x := by
    obtain ⟨k,hk,dk⟩ := sq_step (m := 64) z
    have := root8 (dvd_trans (by decide : (32 : ℤ) ∣ 64) dk)
    omega
  have restricted := (quad.restrict H).square_dvd
  have eq (x : H) : g x.val * f x.val = f x.val := by
    rw [show g x.val = 1 from x.property, one_mul]
  rw [hcard] at restricted
  simp only [eq] at restricted
  have d := root8 (dvd_trans (by decide : (32:ℤ) ∣ 64) restricted)
  have e : (∑ x, g x * f x) = 2 * ∑ x : H, f x.val - ∑ x, f x := by
    have pt (x : G) : g x * f x = 2 * (if x ∈ H then f x else 0) - f x := by
      have mem : x ∈ H ↔ g x = 1 := Iff.rfl
      rcases a.sign x with h|h <;> simp [mem,h]; ring
    simp_rw [pt]
    rw [sum_sub_distrib,← mul_sum,← sum_filter,
      sum_subtype _ (fun x => show _ ↔ x ∈ H by simp) f]
  rw [a.sign.total,hc,n]
  omega

open scoped Classical in
theorem pair_impossible (a : Cubic g r) (b : Cubic f r) (hc : Fintype.card G = 256)
    (quad : IsQuad (fun x => g x * f x)) (t : ℤ) (ht : 0 ≤ t)
    (sum : (∑ x, g x) + ∑ x, f x = -184 - 32 * t) : False := by
  by_cases h : plus g ≤ 82
  · have := a.other hc h quad
    omega
  have low := a.sign.total
  have high := b.sign.total
  have k : plus f ≤ 82 := by omega
  have q' : IsQuad (fun x => f x * g x) := by simpa only [mul_comm] using quad
  have := b.other hc k q'
  omega
end

namespace Action
variable {C : Code} {p : Equiv.Perm Position} (a : Action C p)
local notation "D" => fixedSubcode C p
include a

/-- The sum of the three rotations as a homomorphism to the fixed subcode. -/
def traceMap : C →+ D where
  toFun := a.proj
  map_zero' := by
    apply Subtype.ext
    change (0:C) + a.rot 0 + a.rot (a.rot 0) = 0
    have z : a.rot 0 = 0 := rfl
    rw [z,z,add_zero,add_zero]
  map_add' x y := by
    apply Subtype.ext
    change x + y + a.rot (x+y) + a.rot (a.rot (x+y)) =
      (x + a.rot x + a.rot (a.rot x)) + (y + a.rot y + a.rot (a.rot y))
    simp only [rot_add]
    ac_rfl

local notation "E" => a.traceMap.ker

theorem trace_eq (x : C) : (a.traceMap x).val = x + a.rot x + a.rot (a.rot x) := rfl

/-- The rotation restricted to the kernel of the trace map. -/
def turn (x : E) : E := ⟨a.rot x.val, by
  rw [AddMonoidHom.mem_ker]
  apply Subtype.ext
  rw [a.trace_eq,a.cube_rot]
  have h := congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)
  rw [a.trace_eq] at h
  exact (add_rotate _ _ _).symm.trans h⟩

theorem turn_cube (x : E) : a.turn (a.turn (a.turn x)) = x :=
  Subtype.ext (a.cube_rot _)

/-- The permutation induced by rotation on the trace kernel. -/
def rotE : Equiv.Perm E := ⟨a.turn,fun x => a.turn (a.turn x),a.turn_cube,a.turn_cube⟩

theorem turn_orbit (x : E) : a.rotE (a.rotE x) = x + a.rotE x := by
  apply Subtype.ext
  change a.rot (a.rot x.val) = x.val + a.rot x.val
  have h := congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)
  rw [a.trace_eq] at h
  have k : x.val + a.rot x.val + a.rot (a.rot x.val) = 0 := h
  have eq := congrArg (· + a.rot (a.rot x.val)) k
  rwa [add_assoc, twice, add_zero, zero_add, eq_comm] at eq

theorem coset_quad (b u : C) : IsQuad (fun x : E => q u (x.val+b)) := by
  intro v
  refine ⟨fun x => polar u v.val x.val, fun x => ?_, fun x y => polar_add _ _ _ _, ?_⟩
  · dsimp only [polar]; split <;> simp
  intro x
  change q u (x.val+b) * q u (x.val+v.val+b) =
    q u ((0:C)+b) * q u ((0:C)+v.val+b) * polar u v.val x.val
  rw [zero_add,zero_add,add_comm v.val b,add_right_comm x.val v.val b,
    difference a.hw, difference a.hw, add_comm x.val b, polar_add]
  ring

/-- The phase on the translate of the trace kernel by the fixed word `d`. -/
def value (d : D) (x : E) := phase (x.val+d.val)

theorem cubic (d : D) : Cubic (a.value d) a.rotE where
  zero := by
    change phase ((0:C)+d.val) = 1
    rw [zero_add,a.fixed_phase _ d.property]
  sign x := phase_pm _
  quad u := by
    have eq : diff (a.value d) u = fun x : E => q u.val (x.val+d.val) := by
      funext x
      change phase (x.val+d.val) * phase (x.val+u.val+d.val) = _
      rw [add_right_comm x.val u.val d.val]; rfl
    rw [eq]; exact a.coset_quad _ _
  two x := Subtype.ext (twice x.val)
  add x y := rfl
  cube := a.turn_cube
  orbit := a.turn_orbit
  inv x := by
    change phase (a.rot x.val+d.val) = phase (x.val+d.val)
    rw [← a.rot_fixed d, ← a.rot_add, a.rot_phase,a.rot_fixed]

theorem product_quad (d : D) : IsQuad (fun x => a.value 0 x * a.value d x) := by
  have eq : (fun x => a.value 0 x * a.value d x) = fun x : E => q d.val (x.val+0) := by
    funext x
    change phase (x.val+(0:C)) * phase (x.val+d.val) = _
    rw [add_zero]; rfl
  rw [eq]; exact a.coset_quad _ _

open scoped Classical in
theorem two_cosets [Fintype C] [Fintype E] (d : D) (ne : d ≠ 0)
    (split : ∀ y : D, y = 0 ∨ y = d) (f : C → ℤ) :
    ∑ x : C, f x = (∑ x : E, f x.val) + ∑ x : E, f (x.val+d.val) := by
  let g (x : C) := if x ∈ a.traceMap.ker then f (x+d.val) else 0
  have point (x : C) : f x = (if x ∈ a.traceMap.ker then f x else 0) + g (x+d.val) := by
    have e : a.traceMap (x+d.val) = a.traceMap x + d := a.proj_add x d
    have t : d+d = 0 := Subtype.ext (twice d.val)
    rcases split (a.traceMap x) with h|h <;>
      simp only [g, AddMonoidHom.mem_ker, e, h, add_assoc, twice, t, zero_add, add_zero] <;>
      simp [ne]
  have eq := sum_congr (s₁ := (univ : Finset C)) rfl fun x _ => point x
  have sh : ∑ x, g (x+d.val) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight d.val) _
  rw [sum_add_distrib,sh] at eq
  unfold g at eq
  have part (k : C → ℤ) : (∑ x, if x ∈ a.traceMap.ker then k x else 0) = ∑ x : E, k x.val := by
    rw [← sum_filter (p := fun x => x ∈ a.traceMap.ker)]
    exact sum_subtype _ (fun x => show _ ↔ x ∈ a.traceMap.ker by simp) k
  rw [eq,part f,part (fun x => f (x+d.val))]

open scoped Classical in
theorem impossible [Fintype C] (hc : Fintype.card C = 512)
    (hd : Nat.card (fixedSubcode C p) = 2) : False := by
  let : Fintype (fixedSubcode C p) := Fintype.ofFinite _
  let : Fintype E := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨d,ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card D) 0
  have split (y : D) : y = 0 ∨ y = d := by
    let e := Fintype.equivFin (fixedSubcode C p)
    have b := e.injective.ne ne
    have t : e y = e 0 ∨ e y = e d := by omega
    exact t.imp (fun h => e.injective h) (fun h => e.injective h)
  have e := a.two_cosets d ne split (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,hc] at e
  have he : Fintype.card E = 256 := by omega
  obtain ⟨t,ht,total⟩ := total_phase a.hw hc
  apply pair_impossible (a.cubic 0) (a.cubic d) he (a.product_quad d) t ht
  rw [a.two_cosets d ne split] at total
  have z (x : E) : a.value 0 x = phase x.val := by
    change phase (x.val+(0:C)) = _
    rw [add_zero]
  simp only [z]
  exact total

end Action
end LeanPool.BinaryThreeWeight.Bias

namespace LeanPool.BinaryThreeWeight

/-- No permutation consisting of sixteen 3-cycles preserves a binary
length-48 code of dimension nine with these allowed weights. -/
theorem three_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position) (hp : Preserves C p)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i) : False := by
  let : Fintype C := Fintype.ofFinite C
  have a : Bias.Action C p := ⟨hw,hp,cube,free⟩
  have hc : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  exact a.impossible hc (fixed_size_two C dim hw p hp cube free)

end LeanPool.BinaryThreeWeight
