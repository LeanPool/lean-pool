/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiamondEnumerations

/-!
# Countable blocks in the first uncountable ordinal

Every countable ordinal has a unique expression `ω * α + p` with `p` finite.
This identifies the block coordinates of the Nyikos recursion with its original
ordinal-strip carrier, rather than replacing that carrier by an unrelated model.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.OrdinalCombinatorics

/-- The ordinal at finite position `p` in block `a`. -/
def blockCoordinate (a : OmegaOne) (p : ℕ) : OmegaOne :=
  Ordinal.ToType.mk ⟨Ordinal.omega0 * a.toOrd.val + p, by
    have ha : a.toOrd.val < Ordinal.omega 1 := by
      simpa only [Nat.cast_zero, zero_add, mem_Iio] using a.toOrd.property
    simpa only [Nat.cast_zero, zero_add, mem_Iio] using
      Ordinal.isPrincipal_add_omega 1
        (Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one ha)
        ((Ordinal.natCast_lt_omega0 p).trans Ordinal.omega0_lt_omega_one)⟩

/-- The ordinal represented by the block coordinate. -/
@[simp]
theorem toOrd_blockCoordinate (a : OmegaOne) (p : ℕ) :
    (blockCoordinate a p).toOrd.val = Ordinal.omega0 * a.toOrd.val + p := by
  simp [blockCoordinate, Ordinal.ToType.toOrd]

/-- Block coordinates have unique indices and finite positions. -/
theorem injective_blockCoordinate :
    Function.Injective (fun x : OmegaOne × ℕ ↦ blockCoordinate x.1 x.2) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have he := congrArg (fun x : OmegaOne ↦ x.toOrd.val) h
  simp only [toOrd_blockCoordinate] at he
  have hp : p = q := by
    have hm := congrArg (fun o : Ordinal ↦ o % Ordinal.omega0) he
    simpa only [Ordinal.mul_add_mod_self, Ordinal.natCast_mod_omega0, Nat.cast_inj] using hm
  subst q
  have hab : a.toOrd.val = b.toOrd.val := by
    have hd := congrArg (fun o : Ordinal ↦ o / Ordinal.omega0) he
    simpa only [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 p), add_zero] using hd
  have hab' : a = b := Ordinal.ToType.mk.symm.injective (Subtype.ext hab)
  subst b
  rfl

/-- Every countable ordinal lies in a unique countable block. -/
theorem surjective_blockCoordinate :
    Function.Surjective (fun x : OmegaOne × ℕ ↦ blockCoordinate x.1 x.2) := by
  intro x
  let a : Ordinal := x.toOrd.val / Ordinal.omega0
  have ha : a ∈ Iio (Ordinal.omega ((0 : ℕ) + 1)) :=
    ((Ordinal.le_mul_right a Ordinal.omega0_pos).trans
      (Ordinal.mul_div_le _ _)).trans_lt x.toOrd.property
  obtain ⟨p, hp⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt x.toOrd.val Ordinal.omega0_ne_zero)
  refine ⟨(Ordinal.ToType.mk ⟨a, ha⟩, p), ?_⟩
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  rw [toOrd_blockCoordinate]
  simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  rw [← hp]
  exact Ordinal.div_add_mod _ _

/-- The ordinal representatives have exactly the same strict order. -/
theorem toOrd_lt_iff (a b : OmegaOne) : a.toOrd.val < b.toOrd.val ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

/-- A block point lies before the beginning of another block exactly when its index does. -/
theorem blockCoordinate_lt_start_iff (a b : OmegaOne) (p : ℕ) :
    blockCoordinate a p < blockCoordinate b 0 ↔ a < b := by
  rw [← toOrd_lt_iff, toOrd_blockCoordinate, toOrd_blockCoordinate]
  simp only [Nat.cast_zero, add_zero]
  rw [Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero,
    Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 p), add_zero, toOrd_lt_iff]

/-- The beginning of a block precedes all its positions. -/
theorem start_le_blockCoordinate (a : OmegaOne) (p : ℕ) :
    blockCoordinate a 0 ≤ blockCoordinate a p := by
  apply Ordinal.ToType.mk.symm.le_iff_le.1
  change (blockCoordinate a 0).toOrd.val ≤ (blockCoordinate a p).toOrd.val
  simp only [toOrd_blockCoordinate, Nat.cast_zero, add_zero]
  exact le_self_add

/-- A nonzero countable ordinal that is an ordinal limit is a limit in the small index type. -/
theorem isSuccLimit_of_toOrd {a : OmegaOne} (ha : IsSuccLimit a.toOrd.val) :
    IsSuccLimit a := by
  have hs : IsSuccLimit a.toOrd := by
    constructor
    · rw [not_isMin_iff]
      exact ⟨⟨0, (ha.pos.trans a.toOrd.property)⟩, ha.pos⟩
    · rw [isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
      intro b hb
      obtain ⟨c, hbc, hca⟩ := ha.lt_iff_nonempty_Ioo.1 hb
      exact ⟨⟨c, hca.trans a.toOrd.property⟩, hbc, hca⟩
  simpa only [Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using
    Ordinal.ToType.mk.isNormal.map_isSuccLimit hs

/-- Every block after the initial one starts at a nonzero limit ordinal. -/
theorem isSuccLimit_blockStart (a : OmegaOne) (ha : 0 < a.toOrd.val) :
    IsSuccLimit (blockCoordinate a 0) := by
  apply isSuccLimit_of_toOrd
  rw [toOrd_blockCoordinate]
  simpa only [Nat.cast_zero, add_zero] using
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 ha

/-- The exact bijection between block positions and original countable ordinals. -/
def blockEquiv : OmegaOne × ℕ ≃ OmegaOne :=
  Equiv.ofBijective (fun x ↦ blockCoordinate x.1 x.2)
    ⟨injective_blockCoordinate, surjective_blockCoordinate⟩

/-- The block representation of the original countable-height strip. -/
def blockStripEquiv : (OmegaOne × ℕ) × ℕ ≃ OrdinalStrip :=
  blockEquiv.prodCongr (Equiv.refl ℕ)

/-- The physical first coordinate of a block point is exactly `ω * α + p`. -/
@[simp]
theorem blockStripEquiv_apply (a : OmegaOne) (p q : ℕ) :
    blockStripEquiv ((a, p), q) = (blockCoordinate a p, q) := rfl

/-- A limit in the small ordinal index is an ordinal limit in its original representation. -/
theorem isSuccLimit_toOrd {a : OmegaOne} (ha : IsSuccLimit a) :
    IsSuccLimit a.toOrd.val := by
  have h := Ordinal.ToType.mk.symm.isNormal.map_isSuccLimit ha
  exact h.subtypeVal (IsLowerSet.Iio _)

/-- Every nonzero countable limit ordinal is the beginning of exactly one block. -/
theorem exists_blockStart (a : LimitStage) :
    ∃ b : OmegaOne, ∃ hb : 0 < b.toOrd.val,
      (⟨blockCoordinate b 0, isSuccLimit_blockStart b hb⟩ : LimitStage) = a := by
  obtain ⟨⟨b, p⟩, hp⟩ := surjective_blockCoordinate a.val
  have hlimit := isSuccLimit_toOrd a.property
  rw [← hp, toOrd_blockCoordinate, Ordinal.isSuccLimit_add_iff] at hlimit
  rcases hlimit with hnat | ⟨hzero, hblock⟩
  · exact ((lt_irrefl (p : Ordinal)) (Ordinal.natCast_lt_of_isSuccLimit hnat p)).elim
  · have hpzero : p = 0 := by exact_mod_cast hzero
    subst p
    have hb : 0 < b.toOrd.val := by
      by_contra hn
      have hz : b.toOrd.val = 0 := le_antisymm (le_of_not_gt hn) zero_le
      have hpos := hblock.pos
      rw [hz, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    exact ⟨b, hb, Subtype.ext hp⟩

end TopologyByExample.OrdinalCombinatorics
