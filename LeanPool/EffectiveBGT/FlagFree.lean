/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerClass
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Pigeonhole

/-! Isolating central directions. In a torsion-free nilpotent group,
any element whose positive power centralizes a set does so itself. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W H : Type} [Group W] [Group H] {S T : Finset W} {i r n : ℕ} {x : W}

open Classical in
/-- A subgroup that contains an element whenever it contains a positive power of that element. -/
def Isolated (I : Subgroup W) : Prop := ∀ ⦃x : W⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ I → x ∈ I

open Classical in
/-- The property that an element with a positive power equal to the identity is itself the
identity. -/
def Aperiodic (W : Type) [Group W] : Prop := ∀ ⦃x : W⦄ ⦃n : ℕ⦄, 0 < n → x ^ n = 1 → x = 1

open Classical in
theorem Isolated.quotient {I : Subgroup W} [I.Normal] (h : Isolated I) :
    Aperiodic (W ⧸ I) := by
  intro x n pn e
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at e
  exact (QuotientGroup.eq_one_iff _).mpr (h pn e)

open Classical in
theorem Aperiodic.subgroup (h : Aperiodic W) (U : Subgroup W) : Aperiodic U := by
  intro x n pn e
  exact Subtype.ext (h pn (congrArg Subtype.val e))

open Classical in
theorem Aperiodic.clear [CommGroup Q] (h : Aperiodic Q) (Z : Finset Q) : Clear Z := by
  intro x g ht
  let f (i : ℕ) : ↥Z := ⟨_, ht i⟩
  obtain ⟨a, b, lt, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq : g ^ a = g ^ b := mul_left_cancel (congrArg Subtype.val e : x * g ^ a = x * g ^ b)
  have fix {a b : ℕ} (lt : a < b) (e : g ^ a = g ^ b) : g = 1 := by
    apply h (show 0 < b - a by omega)
    apply mul_left_cancel (a := g ^ a)
    rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, e]
  exact (lt_or_gt_of_ne lt).elim (fun p => fix p eq) (fun p => fix p eq.symm)

open Classical in
theorem coord_pow (h : x ∈ level T (i + 1)) (n : ℕ) :
    coordinate S T i (x ^ n) = (coordinate S T i x) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have e := coord_mul (S := S) (level T (i + 1)).one_mem (level T (i + 1)).one_mem
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  | succ n ih =>
    rw [pow_succ, pow_succ, coord_mul ((level _ _).pow_mem h _) h, ih]

open Classical in
theorem Aperiodic.isolated (h : Aperiodic W) (gen : span S = ⊤)
    (top : upperCentralSeries W r = ⊤) (T : Finset W) : Isolated (level T 0) := by
  intro x n p e
  have drop (i : ℕ) (u : x ∈ level T i) : x ∈ level T 0 := by
    induction i with
    | zero => exact u
    | succ i ih =>
      apply ih
      apply (coord_ker gen u).mp
      have l : x ^ n ∈ level T i := level_mono T (Nat.zero_le _) e
      have z := (coord_ker gen ((level _ _).pow_mem u n)).mpr l
      rw [coord_pow u] at z
      funext a
      exact h.subgroup _ p (congrFun z a)
  exact drop r (by rw [level_top T top]; trivial)

open Classical in
theorem Aperiodic.center_isolated (h : Aperiodic W) (gen : span S = ⊤)
    (top : upperCentralSeries W r = ⊤) : Isolated (center W) := by
  intro x n pn e
  have l := h.isolated gen top S (x := x) pn (level_zero.mpr (fun s _ =>
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp e s).symm))
  rw [← upperCentralSeries_one]
  exact generators gen (fun s hs => level_zero.mp l _ hs)

end BGT.Layers
