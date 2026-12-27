/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Minimum
import Mathlib.Data.Set.Card

/-!
# The first two exponents

Direct counts before two terminal table levels are available.
-/

public section

namespace MarkerExact
open FactorBound FactorBound.PowerTests

/-- At exponent zero every factor comparison succeeds. -/
theorem residual_card_zero (k : ℕ) : Nat.card (Set.range (residual k 0)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨Set.rangeFactorization (residual k 0) FactorBound.initial⟩⟩
  rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩
  apply Subtype.ext
  change residual k 0 q = residual k 0 r
  funext w
  simp [residual, equalAt, mark]

private lemma one_eq {k : ℕ} (hk : 2 ≤ k) (q r : Query)
    (hlen : q.len = 0 ↔ r.len = 0)
    (out : residual k 1 q [] ↔ residual k 1 r []) :
    residual k 1 q = residual k 1 r := by
  funext w
  cases w with
  | nil => exact propext out
  | cons d w =>
    apply congrFun (residual_of_cap (s:=1) hk (extend q d) (extend r d) ?_ ?_ ?_) w
    · simp only [extend, pow_one, Nat.mul_add_mod_of_lt (d.1 false).isLt]
    · simp only [extend, pow_one, Nat.mul_add_mod_of_lt (d.1 true).isLt]
    · simp only [extend, pow_one]
      by_cases h : q.len = 0
      · rw [h, hlen.mp h]
      have u := Nat.le_mul_of_pos_left k (show 0 < q.len by omega)
      have v := Nat.le_mul_of_pos_left k (show 0 < r.len by omega)
      omega

/-- At exponent one a residual is either a zero length, a positive length
with equal factors, or a positive length with unequal factors. -/
theorem residual_card_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (Set.range (residual k 1)) = 3 := by
  let z : Query := ⟨fun _ => 0, 0⟩
  let p : Query := ⟨fun _ => 0, 1⟩
  let m : Query := ⟨fun u => if u then 1 else 0, 1⟩
  let d : Col k := (fun u => if u then ⟨1, by omega⟩ else ⟨0, by omega⟩, ⟨0, by omega⟩)
  have nz : ¬ k ∣ 1 := fun h => by have := Nat.dvd_one.mp h; omega
  have zy : residual k 1 z [] := by simp [residual, equalAt, z]
  have py : residual k 1 p [] := by simp [residual, equalAt, p]
  have mn : ¬ residual k 1 m [] := by
    intro a
    have h := a 0 (by simp [m])
    simp [m, mark, nz] at h
  have yd : residual k 1 z [d] := by simp [residual, equalAt, extend, z, d]
  have nd : ¬ residual k 1 p [d] := by
    intro a
    have h := a 0 (by simp [extend, p, d]; omega)
    simp [extend, p, d, mark, nz] at h
  rw [Nat.card_coe_set_eq, Set.ncard_eq_three]
  refine ⟨residual k 1 z, residual k 1 p, residual k 1 m, ?_, ?_, ?_, ?_⟩
  · exact fun h => nd ((congrFun h [d]).mp yd)
  · exact fun h => mn ((congrFun h []).mp zy)
  · exact fun h => mn ((congrFun h []).mp py)
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩
    by_cases h : q.len = 0
    · exact Or.inl (one_eq hk q z (by simp [z, h]) (by simp [residual, equalAt, h, z]))
    by_cases e : residual k 1 q []
    · exact Or.inr (Or.inl (one_eq hk q p (by simp [p, h]) (iff_of_true e py)))
    · exact Or.inr (Or.inr (one_eq hk q m (by simp [m, h]) (iff_of_false e mn)))
  · rintro (rfl|rfl|rfl)
    · exact ⟨z, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨m, rfl⟩

end MarkerExact
