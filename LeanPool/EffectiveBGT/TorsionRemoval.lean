/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.TorsionFinite

/-! A nilpotent group with torsion-free center is torsion-free.
Consequently the finite normal subgroup constructed above contains
every finite-order element. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W H : Type} [Group W] [Group H] {S : Finset W} {i r n : ℕ} {x : W}

open Classical in
theorem test_pow (h : x ∈ upperCentralSeries W (i + 1)) (p : Path S i) (n : ℕ) :
    test S i (x ^ n) p = (test S i x p) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have e := test_mul (upperCentralSeries W (i + 1)).one_mem
      (upperCentralSeries W (i + 1)).one_mem p
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  | succ n ih =>
    rw [pow_succ, pow_succ, test_mul ((upperCentralSeries _ _).pow_mem h _) h, ih]

open Classical in
theorem Alphabet.of_center (a : Alphabet S r) (c : Aperiodic (center W)) : Aperiodic W := by
  intro x n pn e
  have move (i : ℕ) (u : x ∈ upperCentralSeries W i) : x = 1 := by
    induction i with
    | zero => exact u
    | succ i ih =>
      apply ih
      apply (detect a.gen).mp
      intro p
      let z : center W := ⟨_, central u p⟩
      have l : z ^ n = 1 := by
        apply Subtype.ext
        change (test S i x p) ^ n = 1
        rw [← test_pow u p n]
        exact (detect a.gen).mpr (e.symm ▸ (upperCentralSeries W i).one_mem) p
      exact congrArg Subtype.val (c pn l)
  exact move r (by rw [a.top]; trivial)

open Classical in
theorem Alphabet.free_quotient (a : Alphabet S r) :
    Aperiodic (W ⧸ finiteCore W) := (a.quotient _).of_center (quotient_clear a.core)

open Classical in
theorem Alphabet.no_torsion (a : Alphabet S r) (x : W) :
    x ∈ finiteCore W ↔ IsOfFinOrder x := by
  constructor
  · intro hx
    let := a.core
    obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hx⟩ :
        finiteCore W))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, p, congrArg Subtype.val e⟩
  intro hx
  obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply (QuotientGroup.eq_one_iff _).mp
  apply a.free_quotient p
  rw [← QuotientGroup.mk_pow, e, QuotientGroup.mk_one]

end BGT.Layers
