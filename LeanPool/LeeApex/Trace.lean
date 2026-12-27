/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Density
public import Mathlib.Tactic.FinCases

/-! Choose the three shared vertices, then the three independent ordered pairs. -/

@[expose] public section

noncomputable section
open Finset

namespace Apex

variable {n : ℕ}

open scoped Classical in
private abbrev Positions (n : ℕ) := Fin n × Fin n × Fin n × Pair n × Pair n × Pair n

open scoped Classical in
private def positions (n : ℕ) : (Fin 9 → Fin n) ≃ Positions n where
  toFun f := (f 0, f 1, f 2, (f 3, f 4), (f 5, f 6), (f 7, f 8))
  invFun t i :=
    let (x, y, z, (a, b), (c, d), (e, f)) := t
    match i with
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => a
    | 4 => b
    | 5 => c
    | 6 => d
    | 7 => e
    | _ => f
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

open scoped Classical in
private def product (G : Host n) (t : Positions n) : ℝ :=
  let (x, y, z, p, q, r) := t
  chord G x y p.1 p.2 * chord G x z q.1 q.2 * chord G y z r.1 r.2

open scoped Classical in
private theorem product_eq (G : Host n) (f : Fin 9 → Fin n) :
    product G (positions n f) = if Hom G f then 1 else 0 := by
  change chord G (f 0) (f 1) (f 3) (f 4) * chord G (f 0) (f 2) (f 5) (f 6) *
    chord G (f 1) (f 2) (f 7) (f 8) = _
  simp [chord, Hom, triangle, ite_and]
  split_ifs <;> norm_num

open scoped Classical in
theorem trace_eq (G : Host n) : trace3 G = (homCount G : ℝ) := by
  symm
  rw [homCount, ← sum_boole]
  calc
    _ = ∑ f, product G (positions n f) := sum_congr rfl fun f _ => (product_eq G f).symm
    _ = ∑ t, product G t := (positions n).sum_comp (product G)
    _ = trace3 G := by
      simp only [Positions, Pair, Fintype.sum_prod_type, product, trace3, shadow,
        ← mul_sum, ← sum_mul]

end Apex
