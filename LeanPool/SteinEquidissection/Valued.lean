/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import LeanPool.SteinEquidissection.AreaForm
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Discrete valuations and rank-two lattices, concretely

Let `K` be a field with a valuation `val` and an element `π` such that `val π < 1` and every
nonzero value is an integral power of `val π` (`IsDiscreteAt`). The valuation ring is then a
discrete valuation ring `𝒪` with uniformiser `π`, and `lvl val π m` is the fractional ideal
`π ^ m 𝒪`, as an additive subgroup of `K`.

Instead of rank-two `𝒪`-lattices `L ⊆ 𝒪²` with `L ⊄ π 𝒪²` and determinant of valuation `m`, as in
the paper, we use the following concrete description. Such a lattice is `𝒪 a + π ^ m 𝒪²` for a
primitive vector `a ∈ 𝒪² ∖ π 𝒪²`, it equals `{w ∈ 𝒪² | ω(a, w) ∈ π ^ m 𝒪}`, and two primitive
vectors `a`, `a'` define the same lattice if and only if `ω(a, a') ∈ π ^ m 𝒪`. This file develops
that equivalence relation (`primSetoid`), a representative `primRep` of every class, and a
complementary vector `compl a` with `ω(a, compl a) = 1`, so that `a, compl a` is an adapted basis.
-/

@[expose] public section

namespace SteinEquidissection

variable {K : Type*}


variable [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- `val` is a discrete valuation with uniformiser `π`: `val π < 1` and every nonzero value is
an integral power of `val π`. -/
structure IsDiscreteAt (val : Valuation K Γ₀) (π : K) : Prop where
  lt_one : val π < 1
  ne_zero : π ≠ 0
  discrete : ∀ x : K, x ≠ 0 → ∃ n : ℤ, val x = val π ^ n

/-- The fractional ideal `π ^ m 𝒪 = {x | val x ≤ (val π) ^ m}`, as an additive subgroup. -/
def lvl (val : Valuation K Γ₀) (π : K) (m : ℤ) : AddSubgroup K where
  carrier := {x | val x ≤ val π ^ m}
  zero_mem' := by simp
  add_mem' := fun ha hb => (val.map_add _ _).trans (max_le ha hb)
  neg_mem' := fun ha => by simpa using ha

variable {val : Valuation K Γ₀} {π : K}

theorem mem_lvl {m : ℤ} {x : K} : x ∈ lvl val π m ↔ val x ≤ val π ^ m := Iff.rfl

theorem zpow_mem_lvl (m : ℤ) : π ^ m ∈ lvl val π m := by
  rw [mem_lvl, map_zpow₀]

theorem pi_mem_lvl : π ∈ lvl val π 1 := by
  rw [mem_lvl, zpow_one]

theorem one_mem_lvl : (1 : K) ∈ lvl val π 0 := by
  rw [mem_lvl, map_one, zpow_zero]

/-- If `c * x` lies in `π ^ m 𝒪` and `c` is a unit, then so does `x`. -/
theorem mem_lvl_of_mul_mem {m : ℤ} {c x : K} (hc : val c = 1) (hx : x * c ∈ lvl val π m) :
    x ∈ lvl val π m := by
  rw [mem_lvl, map_mul, hc, mul_one] at hx
  exact hx

namespace IsDiscreteAt

variable (h : IsDiscreteAt val π)
include h

theorem val_pos : 0 < val π := val.pos_iff.2 h.ne_zero

theorem val_ne_zero : val π ≠ 0 := h.val_pos.ne'

theorem lvl_anti {m n : ℤ} (hmn : m ≤ n) : lvl val π n ≤ lvl val π m := fun _ hx =>
  le_trans (mem_lvl.1 hx) ((zpow_le_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one).2 hmn)

theorem mem_lvl_of_le {m n : ℤ} {x : K} (hx : x ∈ lvl val π n) (hmn : m ≤ n) : x ∈ lvl val π m :=
  h.lvl_anti hmn hx

theorem mul_mem_lvl {m n : ℤ} {x y : K} (hx : x ∈ lvl val π m) (hy : y ∈ lvl val π n) :
    x * y ∈ lvl val π (m + n) := by
  rw [mem_lvl, map_mul, zpow_add₀ h.val_ne_zero]
  exact mul_le_mul' hx hy

theorem mul_mem_lvl' {m n k : ℤ} {x y : K} (hx : x ∈ lvl val π m) (hy : y ∈ lvl val π n)
    (hk : k = m + n) : x * y ∈ lvl val π k := hk ▸ h.mul_mem_lvl hx hy

/-- Multiplying by `π ^ k` shifts the level by `k`. -/
theorem zpow_mul_mem_lvl_iff {m k : ℤ} {x : K} :
    π ^ k * x ∈ lvl val π (m + k) ↔ x ∈ lvl val π m := by
  rw [mem_lvl, mem_lvl, map_mul, map_zpow₀, zpow_add₀ h.val_ne_zero, mul_comm]
  exact mul_le_mul_iff_left₀ (zpow_pos h.val_pos k)

theorem div_zpow_mem_lvl {m k j : ℤ} {x : K} (hx : x ∈ lvl val π m) (hj : j = m - k) :
    x / π ^ k ∈ lvl val π j := by
  have h1 : π ^ k * (x / π ^ k) = x := by
    field_simp [zpow_ne_zero k h.ne_zero]
  have h2 : m = j + k := by omega
  rw [← h.zpow_mul_mem_lvl_iff (k := k), h1, ← h2]
  exact hx

/-- Discreteness: a value strictly below `(val π) ^ m` is at most `(val π) ^ (m + 1)`. -/
theorem mem_lvl_succ_of_lt {m : ℤ} {x : K} (hx : val x < val π ^ m) : x ∈ lvl val π (m + 1) := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact (lvl val π (m + 1)).zero_mem
  · obtain ⟨n, hn⟩ := h.discrete x hx0
    rw [hn, zpow_lt_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one] at hx
    rw [mem_lvl, hn, zpow_le_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one]
    omega

theorem mem_lvl_one_of_lt_one {x : K} (hx : val x < 1) : x ∈ lvl val π 1 := by
  have := h.mem_lvl_succ_of_lt (m := 0) (x := x) (by simpa using hx)
  simpa using this

theorem val_eq_one_of_not_mem {x : K} (hx : x ∈ lvl val π 0) (hx1 : x ∉ lvl val π 1) :
    val x = 1 := by
  rw [mem_lvl, zpow_zero] at hx
  refine le_antisymm hx (not_lt.1 fun hlt => hx1 (h.mem_lvl_one_of_lt_one hlt))

theorem not_mem_lvl_one_of_val_eq_one {x : K} (hx : val x = 1) : x ∉ lvl val π 1 := by
  rw [mem_lvl, zpow_one, hx, not_le]
  exact h.lt_one

/-- Every nonzero element is a unit times a power of `π`. -/
theorem exists_zpow_mem {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, x ∈ lvl val π n ∧ x ∉ lvl val π (n + 1) := by
  obtain ⟨n, hn⟩ := h.discrete x hx
  refine ⟨n, hn.le, ?_⟩
  rw [mem_lvl, hn, zpow_le_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one]
  omega

end IsDiscreteAt

/-! ### Vectors -/

/-- Both coordinates of `w` lie in `π ^ m 𝒪`. -/
def LvlVec (val : Valuation K Γ₀) (π : K) (m : ℤ) (w : K × K) : Prop :=
  w.1 ∈ lvl val π m ∧ w.2 ∈ lvl val π m

/-- `w` is a primitive vector of `𝒪²`: its coordinates are integral and one of them is a
unit. -/
def PrimVec (val : Valuation K Γ₀) (π : K) (w : K × K) : Prop :=
  LvlVec val π 0 w ∧ (val w.1 = 1 ∨ val w.2 = 1)

theorem LvlVec.zero (m : ℤ) : LvlVec val π m (0 : K × K) :=
  ⟨(lvl val π m).zero_mem, (lvl val π m).zero_mem⟩

theorem LvlVec.neg {m : ℤ} {w : K × K} (hw : LvlVec val π m w) : LvlVec val π m (-w) :=
  ⟨(lvl val π m).neg_mem hw.1, (lvl val π m).neg_mem hw.2⟩

theorem LvlVec.add {m : ℤ} {w w' : K × K} (hw : LvlVec val π m w) (hw' : LvlVec val π m w') :
    LvlVec val π m (w + w') :=
  ⟨(lvl val π m).add_mem hw.1 hw'.1, (lvl val π m).add_mem hw.2 hw'.2⟩

theorem LvlVec.sub {m : ℤ} {w w' : K × K} (hw : LvlVec val π m w) (hw' : LvlVec val π m w') :
    LvlVec val π m (w - w') :=
  ⟨(lvl val π m).sub_mem hw.1 hw'.1, (lvl val π m).sub_mem hw.2 hw'.2⟩

theorem PrimVec.neg {w : K × K} (hw : PrimVec val π w) : PrimVec val π (-w) :=
  ⟨hw.1.neg, by simpa using hw.2⟩

namespace IsDiscreteAt

variable (h : IsDiscreteAt val π)
include h

theorem lvlVec_of_le {m n : ℤ} {w : K × K} (hw : LvlVec val π n w) (hmn : m ≤ n) :
    LvlVec val π m w :=
  ⟨h.mem_lvl_of_le hw.1 hmn, h.mem_lvl_of_le hw.2 hmn⟩

theorem lvlVec_smul {i j k : ℤ} {c : K} {w : K × K} (hc : c ∈ lvl val π i)
    (hw : LvlVec val π j w) (hk : k = i + j) : LvlVec val π k (c • w) :=
  ⟨h.mul_mem_lvl' hc hw.1 hk, h.mul_mem_lvl' hc hw.2 hk⟩

theorem areaForm_mem_lvl {i j k : ℤ} {a b : K × K} (ha : LvlVec val π i a)
    (hb : LvlVec val π j b) (hk : k = i + j) : areaForm a b ∈ lvl val π k := by
  unfold areaForm
  exact (lvl val π k).sub_mem (h.mul_mem_lvl' ha.1 hb.2 hk)
    (h.mul_mem_lvl' hb.1 ha.2 (by omega))

/-- An integral vector that is not primitive lies in `π 𝒪²`. -/
theorem lvlVec_one_of_not_prim {w : K × K} (hw : LvlVec val π 0 w) (hnp : ¬ PrimVec val π w) :
    LvlVec val π 1 w := by
  have h1 : ¬ val w.1 = 1 := fun h1 => hnp ⟨hw, Or.inl h1⟩
  have h2 : ¬ val w.2 = 1 := fun h2 => hnp ⟨hw, Or.inr h2⟩
  have hw1 := hw.1
  have hw2 := hw.2
  rw [mem_lvl, zpow_zero] at hw1 hw2
  exact ⟨h.mem_lvl_one_of_lt_one (lt_of_le_of_ne hw1 h1),
    h.mem_lvl_one_of_lt_one (lt_of_le_of_ne hw2 h2)⟩

theorem not_prim_of_lvlVec_one {w : K × K} (hw : LvlVec val π 1 w) : ¬ PrimVec val π w := by
  rintro ⟨-, h1 | h1⟩
  · exact h.not_mem_lvl_one_of_val_eq_one h1 hw.1
  · exact h.not_mem_lvl_one_of_val_eq_one h1 hw.2

/-- Transitivity through a primitive vector: if `a'` is primitive, `a` and `w` are integral, and
`ω(a, a')` and `ω(a', w)` lie in `π ^ m 𝒪`, then so does `ω(a, w)`. -/
theorem areaForm_mem_lvl_trans {m : ℤ} {a a' w : K × K} (ha' : PrimVec val π a')
    (ha : LvlVec val π 0 a) (hw : LvlVec val π 0 w) (h1 : areaForm a a' ∈ lvl val π m)
    (h2 : areaForm a' w ∈ lvl val π m) : areaForm a w ∈ lvl val π m := by
  have key := areaForm_three_term a a' w
  have hR : LvlVec val π m (areaForm a' w • a + areaForm a a' • w) :=
    (h.lvlVec_smul h2 ha (by omega)).add (h.lvlVec_smul h1 hw (by omega))
  rw [← key] at hR
  rcases ha'.2 with hu | hu
  · exact mem_lvl_of_mul_mem hu (by simpa using hR.1)
  · exact mem_lvl_of_mul_mem hu (by simpa using hR.2)

end IsDiscreteAt

/-! ### A complement of a primitive vector -/

open Classical in
/-- A vector `compl a` with `ω(a, compl a) = 1`, for a primitive vector `a`. -/
noncomputable def compl (val : Valuation K Γ₀) (a : K × K) : K × K :=
  if val a.1 = 1 then (0, a.1⁻¹) else (-a.2⁻¹, 0)

theorem areaForm_compl {a : K × K} (ha : PrimVec val π a) : areaForm a (compl val a) = 1 := by
  unfold compl
  split_ifs with h1
  · have : a.1 ≠ 0 := fun h0 => by simp [h0] at h1
    simp [areaForm, this]
  · have h2 : val a.2 = 1 := ha.2.resolve_left h1
    have : a.2 ≠ 0 := fun h0 => by simp [h0] at h2
    simp [areaForm, this]

theorem lvlVec_compl {a : K × K} (ha : PrimVec val π a) : LvlVec val π 0 (compl val a) := by
  unfold compl
  split_ifs with h1
  · exact ⟨(lvl val π 0).zero_mem, by simp [mem_lvl, h1]⟩
  · have h2 : val a.2 = 1 := ha.2.resolve_left h1
    exact ⟨by simp [mem_lvl, h2], (lvl val π 0).zero_mem⟩

/-! ### The equivalence relation on primitive vectors -/

/-- Two primitive vectors are equivalent if `ω(a, a') ∈ π ^ m 𝒪`, that is, if they span the same
lattice `𝒪 a + π ^ m 𝒪²`. -/
def primSetoid (h : IsDiscreteAt val π) (m : ℤ) : Setoid {a : K × K // PrimVec val π a} where
  r a a' := areaForm a.val a'.val ∈ lvl val π m
  iseqv :=
    { refl := fun a => by rw [areaForm_self]; exact (lvl val π m).zero_mem
      symm := fun {a a'} haa' => by
        rw [areaForm_swap]; exact (lvl val π m).neg_mem haa'
      trans := fun {a a' a''} h1 h2 =>
        h.areaForm_mem_lvl_trans a'.property a.property.1 a''.property.1 h1 h2 }

/-- A representative of the class of the primitive vector `a`, depending only on the class. -/
noncomputable def primRep (h : IsDiscreteAt val π) (m : ℤ) (a : {a : K × K // PrimVec val π a}) :
    {a : K × K // PrimVec val π a} :=
  (Quotient.mk (primSetoid h m) a).out

theorem primRep_rel (h : IsDiscreteAt val π) (m : ℤ) (a : {a : K × K // PrimVec val π a}) :
    areaForm (primRep h m a).val a.val ∈ lvl val π m :=
  Quotient.exact (s := primSetoid h m) (Quotient.out_eq _)

theorem primRep_eq (h : IsDiscreteAt val π) (m : ℤ) {a a' : {a : K × K // PrimVec val π a}}
    (haa' : areaForm a.val a'.val ∈ lvl val π m) : primRep h m a = primRep h m a' := by
  unfold primRep
  rw [Quotient.sound (s := primSetoid h m) haa']

end SteinEquidissection
