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

public import LeanPool.Distance42.FlatGap
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Automatic full support in length 42

The character calculations adapt the private lemmas of FlatMoments.
Keeping the zero frequency gives the corrected moment equations.
The point-set lemmas from PointBound already control the kernel slices.
-/

@[expose] public section
namespace FlatGap
open Finset FlatMoments
noncomputable section

namespace AutoSupport
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open scoped Classical in
/-- Integer sign of a binary symbol. -/
private def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private theorem sgn_add : ∀ u v : ZMod 2, sgn (u + v) = sgn u * sgn v := by decide

open scoped Classical in
private theorem orthogonal (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    ∑ v, sgn (a v) = 0 := by
  obtain ⟨u,hu⟩ := Classical.not_forall.mp (show ¬∀ v, a v = 0 from
    fun h => ha (LinearMap.ext h))
  have eq := Equiv.sum_comp (Equiv.addRight u) (fun v => sgn (a v))
  have neg (v : V) : sgn (a (v + u)) = -sgn (a v) := by
    rw [map_add, sgn_add, show sgn (a u) = -1 by simp [sgn, hu], mul_neg_one]
  change (∑ v, sgn (a (v + u))) = ∑ v, sgn (a v) at eq
  simp only [neg, sum_neg_distrib] at eq
  omega

omit [Fintype V] in
private theorem sum_zero_iff (a b : V →ₗ[ZMod 2] ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ (DFunLike.congr_fun h x)
  · rintro rfl
    apply LinearMap.ext
    intro x
    exact (by decide : ∀ p : ZMod 2, p + p = 0) _

open scoped Classical in
private theorem cross (hv : Fintype.card V = 64) (a b : V →ₗ[ZMod 2] ZMod 2) :
    (∑ v, sgn (a v) * sgn (b v)) = if a = b then (64 : ℤ) else 0 := by
  by_cases h : a = b
  · have one (v : V) : sgn (b v) * sgn (b v) = 1 := by unfold sgn; split <;> norm_num
    simp [h, one, hv]
  · rw [ite_eq_right h]
    simpa only [LinearMap.add_apply, sgn_add] using orthogonal (a+b) (mt (sum_zero_iff a b).mp h)

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
/-- Sum of the coordinate signs for a given message. -/
private def signed (v : V) : ℤ := ∑ j, sgn (i j v)

open scoped Classical in
omit [Fintype V] in
private theorem signed_eq (v : V) : signed i v = 42 - 2 * (weight i v : ℤ) := by
  have bit (j : Fin 42) : sgn (i j v) = 1 - (if i j v ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : i j v = 0 <;> simp [sgn,h]
  simp only [signed, bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, weight]
  omega

open scoped Classical in
private theorem second (hv : Fintype.card V = 64) :
    ∑ v, signed i v ^ 2 = 64 * (42 + (ordered i : ℤ)) := by
  have row (v : V) : signed i v ^ 2 = ∑ p : Fin 42 × Fin 42,
      sgn (i p.1 v) * sgn (i p.2 v) := by
    rw [Fintype.sum_prod_type, signed, sq, sum_mul]
    simp only [mul_sum]
  have pair (p : Fin 42 × Fin 42) :
      (∑ v, sgn (i p.1 v) * sgn (i p.2 v)) =
        (if p.1 = p.2 then 64 else 0 : ℤ) +
        (if p.1 ≠ p.2 ∧ i p.1 = i p.2 then 64 else 0 : ℤ) := by
    rw [cross hv]
    by_cases h : p.1 = p.2 <;> simp [h]
  have diag : (∑ p : Fin 42 × Fin 42, if p.1 = p.2 then (64 : ℤ) else 0) = 42 * 64 := by
    rw [Fintype.sum_prod_type]
    simp
  simp_rw [row]
  rw [sum_comm]
  simp_rw [pair]
  rw [sum_add_distrib, diag]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ordered]
  omega

open scoped Classical in
omit [Module (ZMod 2) V] in
private theorem one_zero : (univ.filter fun v : V => v = 0).card = 1 := by
  rw [show (univ.filter fun v : V => v = 0) = {0} by ext v; simp, card_singleton]

open scoped Classical in
private theorem spectral_totals (hv : Fintype.card V = 64)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    (∑ v, signed i v) = 168 - 8 * (count i 24 : ℤ) - 16 * (count i 28 : ℤ) ∧
    (∑ v, signed i v ^ 2) = 2016 + 32 * (count i 24 : ℤ) + 192 * (count i 28 : ℤ) := by
  have row (v : V) :
      signed i v = 2 + (if v = 0 then 40 else 0 : ℤ) -
        (if weight i v = 24 then 8 else 0 : ℤ) - (if weight i v = 28 then 16 else 0 : ℤ) ∧
      signed i v ^ 2 = 4 + (if v = 0 then 1760 else 0 : ℤ) +
        (if weight i v = 24 then 32 else 0 : ℤ) + (if weight i v = 28 then 192 else 0 : ℤ) := by
    rw [signed_eq]
    by_cases h : v = 0
    · subst v
      norm_num [weight]
    rcases hw v h with t|t|t <;> norm_num [h,t]
  constructor
  · simp_rw [fun v => (row v).1]
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, card_univ, hv, count, one_zero]
    omega
  · simp_rw [fun v => (row v).2]
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      card_univ, hv, count, one_zero]
    omega

open scoped Classical in
private theorem transform (hv : Fintype.card V = 64) (a : V →ₗ[ZMod 2] ZMod 2) :
    (∑ v, signed i v * sgn (a v)) = 64 * (FlatMoments.multiplicity i a : ℤ) := by
  simp only [signed, sum_mul]
  rw [sum_comm]
  simp_rw [cross hv]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, FlatMoments.multiplicity]
  omega

open scoped Classical in
private theorem first (hv : Fintype.card V = 64) :
    ∑ v, signed i v = 64 * (FlatMoments.multiplicity i 0 : ℤ) := by
  simpa [sgn] using transform i hv 0

open scoped Classical in
private theorem corrected_moments (hv : Fintype.card V = 64)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    ordered i + 4 * FlatMoments.multiplicity i 0 = 2 * count i 28 ∧
    (centre i).card + 2 * count i 28 + 8 * FlatMoments.multiplicity i 0 = 21 := by
  obtain ⟨h₁,h₂⟩ := spectral_totals i hv hw
  rw [first i hv] at h₁
  rw [second i hv] at h₂
  change _ ∧ count i 24 + 2 * count i 28 + 8 * FlatMoments.multiplicity i 0 = 21
  omega

open scoped Classical in
private theorem corrected_partial (hv : Fintype.card V = 64)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    partialCount i a 24 + 2 * partialCount i a 28 + 4 * FlatMoments.multiplicity i a +
      4 * FlatMoments.multiplicity i 0 = 13 := by
  have row (v : V) :
      signed i v + signed i v * sgn (a v) =
        2 + 2 * sgn (a v) + (if v = 0 then 80 else 0 : ℤ) -
        (if weight i v = 24 ∧ a v = 0 then 16 else 0 : ℤ) -
        (if weight i v = 28 ∧ a v = 0 then 32 else 0 : ℤ) := by
    rw [signed_eq]
    by_cases h : v = 0
    · subst v
      norm_num [weight,sgn]
    rcases hw v h with t|t|t <;> by_cases z : a v = 0 <;> norm_num [h,t,z,sgn]
  have h := sum_congr (s₁ := univ) rfl (fun v _ => row v)
  simp only [sum_sub_distrib, sum_add_distrib, first i hv, transform i hv, ← mul_sum,
    orthogonal a ha, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, card_univ, hv, one_zero] at h
  unfold partialCount
  omega

open scoped Classical in
/-- Every kernel contains at least three central messages.
The one-slice may be empty, in which case the kernel contains the whole set. -/
private theorem central_lower (orth : PointGap.Orthogonal (centre i))
    (odd : Odd (centre i).card) (a : V →ₗ[ZMod 2] ZMod 2) :
    3 ≤ partialCount i a 24 := by
  have e := card_filter_add_card_filter_not (s := centre i) (fun x => a x = 1)
  have opp : ((centre i).filter fun x => ¬a x = 1).card = partialCount i a 24 := by
    have bit : ∀ z : ZMod 2, (¬z = 1) ↔ z = 0 := by decide
    simp only [bit, centre, filter_filter, partialCount]
  rw [opp] at e
  change (PointGap.part (centre i) a).card + partialCount i a 24 = _ at e
  by_cases h : (PointGap.part (centre i) a).Nonempty
  · have lower := (PointGap.cuts orth (nz i) odd a h).2
    omega
  · have size := PointGap.odd_gap _ (nz i) orth odd
    rw [not_nonempty_iff_eq_empty.mp h, card_empty] at e
    omega

open scoped Classical in
omit [Fintype V] in
private theorem no_collisions (bound : ∀ a, FlatMoments.multiplicity i a ≤ 1) :
    ordered i = 0 := by
  unfold ordered
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ne,he⟩ := (mem_filter.mp hp).2
  have small : (univ.filter fun j => i j = i p.1).card ≤ 1 := bound _
  exact ne (card_le_one.mp small p.1 (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    p.2 (mem_filter.mpr ⟨mem_univ _,he.symm⟩))

end AutoSupport

open scoped Classical in
open AutoSupport in
/-- For 64 binary messages with these three possible nonzero weights,
all 42 coordinate forms are automatically nonzero. -/
theorem auto_support {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (hv : Fintype.card V = 64)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    ∀ j, i j ≠ 0 := by
  obtain ⟨coll,tot⟩ := corrected_moments i hv hw
  have odd : Odd (centre i).card :=
    ⟨10 - count i 28 - 4 * FlatMoments.multiplicity i 0, by omega⟩
  have parity := orth i hv hw
  have gap := PointGap.odd_gap _ (nz i) parity odd
  intro j hj
  have pos : 0 < FlatMoments.multiplicity i 0 :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have one : FlatMoments.multiplicity i 0 = 1 := by omega
  have bound (a : V →ₗ[ZMod 2] ZMod 2) : FlatMoments.multiplicity i a ≤ 1 := by
    by_cases ha : a = 0
    · exact ha.symm ▸ one.le
    have s := corrected_partial i hv hw a ha
    have lo := central_lower i parity odd a
    omega
  have zero := no_collisions i bound
  omega

open scoped Classical in
/-- A larger message space would contain a six-dimensional subspace
inside the kernel of its first coordinate, contradicting automatic support. -/
theorem finrank_le_six {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    Module.finrank (ZMod 2) V ≤ 6 := by
  by_contra! high
  let : Module.Finite (ZMod 2) V :=
    Module.finite_of_finrank_pos (show 0 < Module.finrank (ZMod 2) V by omega)
  have dim := (i 0).finrank_range_add_finrank_ker
  have ran := (LinearMap.range (i 0)).finrank_le
  rw [Module.finrank_self] at ran
  have large : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (i 0)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp large
  let k : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun j => ((i j).comp (LinearMap.ker (i 0)).subtype).comp f
  have w (v : Fin 6 → ZMod 2) (hv : v ≠ 0) :
      weight k v = 20 ∨ weight k v = 24 ∨ weight k v = 28 := by
    have nonzero : (f v).val ≠ 0 := by
      intro eq
      exact hv (hf (by rw [map_zero]; exact Subtype.ext eq))
    exact hw (f v).val nonzero
  have size : Fintype.card (Fin 6 → ZMod 2) = 64 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rfl
  exact auto_support k size w 0 (LinearMap.ext fun v => (f v).property)

end
end FlatGap
