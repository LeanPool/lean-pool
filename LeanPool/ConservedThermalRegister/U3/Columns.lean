/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Arithmetic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # U3 Columns -/

@[expose] public section
namespace U3
open Finset
/-- The switch law for a column. A flagged column uses a fair bit and an unflagged column uses
zero. -/
def switchP : Bool → Bool → ℚ
  | true, _ => 1 / 2
  | false, false => 1
  | false, true => 0
/-- The largest switch mass at a fixed flag, equal to one half for a flagged column and one
otherwise. -/
def cap (flag : Bool) : ℚ := if flag then 1 / 2 else 1

theorem switch_probability (flag b : Bool) :
    0 ≤ switchP flag b ∧ switchP flag b ≤ cap flag ∧ (∑ l, switchP flag l) = 1 := by
  cases flag <;> cases b <;> norm_num [switchP, cap, Fintype.sum_bool]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
/-- Sum the edge weights arriving at `v` through the selected endpoint map. -/
def incoming (endpt : E → V) (t : E → ℚ) (v : V) : ℚ :=
  ∑ e, if endpt e = v then t e else 0
/-- The mass at `v` left after removing the contributions from both sets of edge endpoints. -/
def remMass (f : V → ℚ) (t : E → ℚ) (lo hi : E → V) (v : V) : ℚ :=
  f v - incoming lo t v - incoming hi t v

theorem incidence_sum (g : E → V) (t : E → ℚ) (φ : V → ℚ) :
    ∑ v, incoming g t v * φ v = ∑ e, t e * φ (g e) := by
  simp only [incoming, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem edge_test (f : V → ℚ) (t : E → ℚ) (lo hi : E → V) (φ : V → ℚ) :
    (∑ v, remMass f t lo hi v * φ v) + (∑ e, t e * (φ (lo e) + φ (hi e))) =
        ∑ v, f v * φ v := by
  simp only [remMass, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    incidence_sum]
  ring

/-- Flag edge descriptors for a random endpoint switch and leave vertex descriptors unflagged. -/
def flagOf {V E : Type*} : V ⊕ E → Bool := Sum.elim (fun _ => false) (fun _ => true)
/-- Mass of a descriptor. A vertex has its residual mass and an edge carries twice its endpoint
weight. -/
def descrP (f : V → ℚ) (t : E → ℚ) (lo hi : E → V) : V ⊕ E → ℚ :=
  Sum.elim (remMass f t lo hi) (fun e => 2 * t e)
/-- The reference atom of a descriptor, using the vertex itself or the low endpoint of an edge. -/
def baseAt {V E : Type*} (lo : E → V) : V ⊕ E → V := Sum.elim id lo
/-- The atom selected by a descriptor and its switch bit. Only a true bit on an edge selects its
high endpoint. -/
def atomAt {V E : Type*} (lo hi : E → V) (s : V ⊕ E) (b : Bool) : V :=
  match s with
  | .inl v => v
  | .inr e => if b then hi e else lo e

theorem descriptor_test (f : V → ℚ) (t : E → ℚ) (lo hi : E → V) (φ : V → ℚ) :
    (∑ s, descrP f t lo hi s * ∑ b, switchP (flagOf s) b * φ (atomAt lo hi s b)) =
        ∑ v, f v * φ v := by
  rw [Fintype.sum_sum_type]
  calc
    _ = (∑ v, remMass f t lo hi v * φ v) + (∑ e, t e * (φ (lo e) + φ (hi e))) := by
      congr 1
      · apply sum_congr rfl
        intro v _
        simp [descrP, flagOf, atomAt, switchP]
      · apply sum_congr rfl
        intro e _
        simp only [descrP, flagOf, atomAt, Sum.elim_inr, switchP, Fintype.sum_bool,
          ite_true, Bool.false_eq_true, ite_false]
        ring
    _ = _ := edge_test f t lo hi φ

omit [Fintype V] in
theorem descriptor_nonnegative (f : V → ℚ) (t : E → ℚ) (lo hi : E → V)
    (ht : ∀ e, 0 ≤ t e) (hf : ∀ v, incoming lo t v + incoming hi t v ≤ f v)
    (s : V ⊕ E) : 0 ≤ descrP f t lo hi s := by
  cases s with
  | inl v => change 0 ≤ f v - _-_; linarith [hf v]
  | inr e => change 0 ≤ 2 * t e; linarith [ht e]

theorem descriptor_normalized (f : V → ℚ) (t : E → ℚ) (lo hi : E → V)
    (hf : ∑ v, f v = 1) : ∑ s, descrP f t lo hi s = 1 := by
  simpa only [mul_one, (switch_probability _ false).2.2,
    hf] using descriptor_test f t lo hi (fun _ => 1)

theorem descriptor_flag_mass (f : V → ℚ) (t : E → ℚ) (lo hi : E → V) :
    (∑ s, if flagOf s = true then descrP f t lo hi s else 0) = 2 * ∑ e, t e := by
  simp [Fintype.sum_sum_type, flagOf, descrP, Finset.mul_sum]

end U3
