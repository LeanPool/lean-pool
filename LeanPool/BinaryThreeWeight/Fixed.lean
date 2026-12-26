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

public import LeanPool.BinaryThreeWeight.Quadratic
import all LeanPool.BinaryThreeWeight.Reduction
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Projection onto the fixed code and the weight signs on each of its cosets. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Bias
open Finset

variable {C : Code} {p : Equiv.Perm Position}

open scoped Classical in
/-- A fixed-point-free coordinate symmetry of order three on a code with allowed weights. -/
structure Action (C : Code) (p : Equiv.Perm Position) : Prop where
  hw : AllowedWeights C
  hp : Preserves C p
  cube : ∀ i, p (p (p i)) = i
  free : ∀ i, p i ≠ i

local notation "D" => fixedSubcode C p

namespace Action
variable (a : Action C p)
include a

/-- Reindex a codeword by the coordinate symmetry. -/
def rot (x : C) : C := ⟨_, a.hp x⟩

theorem cube_rot (x : C) : a.rot (a.rot (a.rot x)) = x := by
  apply Subtype.ext
  funext i
  exact congrArg x.val (a.cube i)

/-- The codeword permutation induced by rotation. -/
def perm : Equiv.Perm C := ⟨a.rot, fun x => a.rot (a.rot x), a.cube_rot, a.cube_rot⟩

theorem rot_add (x y : C) : a.rot (x+y) = a.rot x + a.rot y := rfl

theorem rot_fixed (d : D) : a.rot d.val = d.val := Subtype.ext (funext d.property)

/-- The fixed word obtained by adding a codeword and its two rotations. -/
def proj (x : C) : D :=
  ⟨x + a.rot x + a.rot (a.rot x), by
    change ∀ i, _ = _
    intro i
    change x.val (p i) + x.val (p (p i)) + x.val (p (p (p i))) = x.val i + _ + _
    rw [a.cube]
    ac_rfl⟩

theorem proj_add (x : C) (d : D) : a.proj (x+d.val) = a.proj x + d := by
  apply Subtype.ext
  change x + d.val + a.rot (x+d.val) + a.rot (a.rot (x+d.val)) =
    x + a.rot x + a.rot (a.rot x) + d.val
  simp only [rot_add, rot_fixed]
  calc
    _ = x + a.rot x + a.rot (a.rot x) + d.val + (d.val + d.val) := by ac_rfl
    _ = _ := by rw [twice, add_zero]

open scoped Classical in
theorem fixed_phase (x : C) (hx : x ∈ D) : phase x = 1 := by
  by_cases h : x = 0
  · subst x; simp [phase, weight, hammingNorm]
  simp [phase, weight_of_fixed C a.hw p a.cube a.free x hx h]

open scoped Classical in
theorem fixed_q (d : D) (x : C) (hx : x ∈ D) : q d.val x = 1 := by
  rw [q, a.fixed_phase _ hx, a.fixed_phase _ ((fixedSubcode C p).add_mem hx d.property), one_mul]

open scoped Classical in
theorem rot_phase (x : C) : phase (a.rot x) = phase x := by
  have w : weight (a.rot x).val = weight x.val := by
    unfold weight hammingNorm
    rw [card_filter, card_filter]
    exact Equiv.sum_comp p (fun i => if x.val i ≠ 0 then 1 else 0)
  rw [phase, w]; rfl

theorem rot_q (d : D) (x : C) : q d.val (a.rot x) = q d.val x := by
  have e : a.rot x + d.val = a.rot (x+d.val) := by rw [rot_add, rot_fixed]
  rw [q, e, rot_phase, rot_phase]; rfl

theorem invariant (d e : D) (x : C) : q d.val (x + e.val) = q d.val x := by
  have step (y : C) : q d.val (y+e.val) = q d.val y * polar d.val e.val y := by
    rw [quadratic a.hw _ (a.fixed_phase _ d.property), a.fixed_q d _ e.property, mul_one]
  have inv (y : C) : polar d.val e.val (a.rot y) = polar d.val e.val y := by
    have t := step (a.rot y)
    rw [show a.rot y + e.val = a.rot (y+e.val) by rw [rot_add, rot_fixed],
      a.rot_q, a.rot_q, step] at t
    rcases q_pm d.val y with h|h <;> simp [h] at t <;> exact t.symm
  have h := step (a.proj x).val
  rw [a.fixed_q d _ ((fixedSubcode C p).add_mem (a.proj x).property e.property),
    a.fixed_q d _ (a.proj x).property, one_mul] at h
  change 1 = polar d.val e.val (x + a.rot x + a.rot (a.rot x)) at h
  rw [polar_add, polar_add, inv, inv, inv] at h
  have r : polar d.val e.val x = 1 := by
    unfold polar at h ⊢
    split <;> first | rfl | simp_all
  rw [step, r, mul_one]

theorem linear (x : C) (d e : D) : q (d+e).val x = q d.val x * q e.val x := by
  rw [← a.invariant e d x]
  change phase x * phase (x + (d.val+e.val)) =
    phase x * phase (x+d.val) * (phase (x+d.val) * phase (x+d.val+e.val))
  rw [← add_assoc]
  rcases phase_pm (x+d.val) with h|h <;> rw [h] <;> ring

open scoped Classical in
/-- The sign derivative has support in free orbits. -/
theorem triples [Fintype C] (d : D) : 3 ∣ (univ.filter fun x : C => q d.val x = -1).card := by
  apply three_dvd a.perm a.cube_rot
  · intro x
    change q d.val (a.rot x) = -1 ↔ _
    rw [a.rot_q]
  · intro x hx he
    have f : x ∈ D := fun i => congrFun (congrArg Subtype.val he) i
    rw [a.fixed_q d _ f] at hx
    contradiction

open scoped Classical in
theorem inv_sum [Fintype C] [Fintype D] (f : C → ℤ)
    (inv : ∀ (x : C) (d : D), f (x + d.val) = f x) :
    (Fintype.card D : ℤ) ∣ ∑ x, f x := by
  let g (x : C) := if a.proj x = 0 then f x else 0
  have split (x : C) : f x = ∑ d : D, g (x+d.val) := by
    have h (d : D) : a.proj (x+d.val) = 0 ↔ d = -(a.proj x) := by
      rw [proj_add, add_comm]
      exact (eq_neg_iff_add_eq_zero (a := d) (b := a.proj x)).symm
    simp [g, h, inv]
  refine ⟨∑ x, g x, ?_⟩
  simp_rw [split]
  rw [sum_comm]
  have perm (d : D) : ∑ x, g (x+d.val) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight d.val) g
  simp [perm]

open scoped Classical in
/-- There are six positions with zero fixed label. On these positions every
word has even weight, which rules out a constant-weight-24 nontrivial coset. -/
theorem no_flat [Fintype D] (hd : Fintype.card D = 8) (x : C)
    (outside : x ∉ D) (flat : ∀ d : D, phase (x + d.val) = 1) : False := by
  let Z : Mask := fun i => ∀ d : D, d.val.val i = 0
  have z6 : (univ.filter Z).card = 6 := by
    have m := label_multiplicity (fixedSubcode C p) (fun y hy =>
      weight_of_fixed C a.hw p a.cube a.free y.val y.property
        (fun h => hy (Subtype.ext h))) 0
    rw [Nat.card_eq_fintype_card, hd] at m
    change 8 * (univ.filter Z).card = 48 at m
    omega
  have even : 2 ∣ wt Z x := by
    have r (y : C) : wt Z (a.rot y) = wt Z y := by
      have inv (i : Position) : Z (p i) ↔ Z i := by
        unfold Z
        exact forall_congr' fun d => by rw [show d.val.val (p i) = _ from d.property i]
      unfold wt
      conv_rhs => rw [← Equiv.sum_comp p]
      apply sum_congr rfl
      intro i _
      have eq : (a.rot y).val i = y.val (p i) := rfl
      simp only [eq, inv]
    have z0 : wt Z (a.proj x).val = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases h : Z i
      · simp [h (a.proj x)]
      simp [h]
    change wt Z (x+a.rot x+a.rot (a.rot x)) = 0 at z0
    have h := wt_add Z (x+a.rot x) (a.rot (a.rot x))
    have j := wt_add Z x (a.rot x)
    rw [z0, r, r] at h
    rw [r] at j
    omega
  have row (d : D) : signedWeight (x+d.val).val = 0 := by
    have ne : x + d.val ≠ 0 := by
      intro h
      apply outside
      have e : x = d.val := by
        have h' := congrArg (· + d.val) h
        simpa only [add_assoc, twice, add_zero, zero_add] using h'
      rw [e]; exact d.property
    have h := flat d
    rw [phase] at h
    rw [signed_eq]
    have := a.hw _ ne
    split at h <;> omega
  have col (i : Position) : ∑ d : D, sign ((x+d.val).val i) =
      (if Z i then 8 else 0) - 16 * (if Z i ∧ x.val i ≠ 0 then 1 else 0) := by
    let f : (fixedSubcode C p) →+ ZMod 2 :=
      ⟨⟨fun d => d.val.val i, rfl⟩, fun _ _ => rfl⟩
    have h := orthogonal (G := ↥(fixedSubcode C p)) f
    rw [hd] at h
    change (∑ d : D, sign (d.val.val i)) = if Z i then (↑(8:ℕ) : ℤ) else 0 at h
    change (∑ d : D, sign (x.val i + d.val.val i)) = _
    simp only [sign_add, ← mul_sum, h]
    by_cases hz : Z i <;> by_cases b : x.val i = 0 <;> norm_num [hz, b, sign]
  have t : ∑ d : D, signedWeight (x+d.val).val = 0 := sum_eq_zero fun d _ => row d
  unfold signedWeight at t
  rw [sum_comm] at t
  have card : ((univ.filter fun i => Z i ∧ x.val i ≠ 0).card) = wt Z x := by
    rw [card_filter]
    unfold wt
    apply sum_congr rfl
    intro i _
    by_cases h : Z i <;> simp [h]
  simp only [col, sum_sub_distrib, ← mul_sum] at t
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, z6, card, nsmul_eq_mul, nsmul_eq_mul] at t
  omega

open scoped Classical in
theorem phase_coset [Fintype D] (hd : Fintype.card D = 8) (x : C) :
    ∑ d : D, phase (x+d.val) =
      (if x ∈ D then 16 else 0) - ∑ d : D, q d.val x := by
  by_cases hx : x ∈ D
  · have s (d : D) := a.fixed_phase _ ((fixedSubcode C p).add_mem hx d.property)
    simp [s, a.fixed_q _ x hx, hx, hd]
  rw [ite_eq_right hx]
  have eq : (∑ d : D, q d.val x) = phase x * ∑ d : D, phase (x+d.val) := by
    simp only [q, mul_sum]
  rcases phase_pm x with h|h
  · have bad : ¬ ∀ d : D, q d.val x = 1 := by
      intro k
      apply a.no_flat hd x hx
      intro d
      simpa [q, h] using k d
    obtain ⟨u,hu⟩ := Classical.not_forall.mp bad
    have neg := (q_pm u.val x).resolve_left hu
    have e := Equiv.sum_comp (Equiv.addRight u) (fun d : D => q d.val x)
    change (∑ d : D, q (d+u).val x) = ∑ d : D, q d.val x at e
    simp only [a.linear, neg, mul_neg_one, sum_neg_distrib] at e
    rw [h, one_mul] at eq
    omega
  rw [eq, h]; ring

end Action
end LeanPool.BinaryThreeWeight.Bias
