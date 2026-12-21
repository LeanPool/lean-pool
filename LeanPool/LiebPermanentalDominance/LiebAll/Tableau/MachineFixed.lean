/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MachineTerms

/-! # Enclosures at a fixed marked letter -/

public section

namespace Lieb.Tableau
namespace Machine

variable {n H t d : ℕ} {p : Nat.Partition n} {z : ℂ} {v : Table} {u : Input}
variable {cs : List (List (Fin n))} {i : Fin n}

theorem Admissible.divide (hu : Admissible u p z H) {a : Box} {x : ℂ}
    (ha : a.Contains x) : (Box.divide u.lo u.hi a).Contains (z^2*x) :=
  ha.divide hu.pos hu.lower hu.upper hu.norm

theorem fixed_zero (p : Nat.Partition n) (z : ℂ) (hz : n * z ^ 2 = 1)
    (i : Fin n) (cs : List (List (Fin n))) (h : cs.flatten.Nodup) :
    markedY p z i (starPoly 0) [] cs =
      unmarkedY p z cs + z^2 * (-((lengths cs).sum * unmarkedY p z cs)) := by
  have hn := Finset.card_le_univ cs.flatten.toFinset
  rw [List.toFinset_card_of_nodup h, Fintype.card_fin] at hn
  rw [starPoly, markedY_one, lengths_sum]
  simp only [unmarkedY, List.flatten_cons, List.singleton_append, List.length_cons,
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, cycles_cons,
    List.formPerm_singleton, one_mul]
  rw [show cs.flatten.length + 1 + (cs.length + 1) = cs.flatten.length + cs.length + 2 by omega,
    pow_add]
  linear_combination (n.descFactorial cs.flatten.length : ℂ) * z^(cs.flatten.length + cs.length) *
    (spechtChar p (cycles cs) / spechtChar p 1) * hz

theorem Sound.unmarked (hv : Sound p z H t v) (h : cs.flatten.Nodup) (hb : Blocks cs)
    (hd : cs.flatten.length ≤ H) (ht : cs.flatten.length ≤ t)
    {m : ℕ} {q : List ℕ} (he : lengths cs = m :: q) :
    (v (m-1) q 0).1.Contains (unmarkedY p z cs) := by
  cases cs with
  | nil => cases he
  | cons a cs =>
    have ha := hb a (by simp)
    cases a with
    | nil => simp at ha
    | cons b ys =>
      simp only [lengths, List.map_cons, List.length_cons, List.cons.injEq] at he
      rw [← he.1, ← he.2, Nat.add_sub_cancel, ← markedY_one]
      simp only [List.flatten_cons, List.length_append, List.length_cons] at hd ht
      exact (hv b ys cs 0 h (fun _ e => hb _ (List.mem_cons_of_mem _ e))
        (by omega) (by omega)).1

theorem fixed_contains (hu : Admissible u p z H) (hv : Sound p z H t v)
    (h : (i :: cs.flatten).Nodup) (hb : Blocks cs)
    (hd : cs.flatten.length + d < H) (ht : cs.flatten.length ≤ t) :
    (fixed u v (lengths cs) d).Contains (markedY p z i (starPoly d) [] cs) := by
  have hc := h.of_cons
  have hm := hu.moment i d (by omega)
  cases he : lengths cs with
  | nil =>
    have he' : cs = [] := by simpa [lengths] using he
    subst cs
    rw [markedY_fixed_average _ _ _ _ hc hb.ne h.notMem, hu.norm]
    simpa [fixed] using hm
  | cons m q =>
    have hv' := hv.unmarked hc hb (by omega) ht he
    rw [fixed]
    split
    · next heq =>
      subst d
      rw [fixed_zero _ _ hu.norm _ _ hc, he]
      exact hv'.add (hu.divide (hv'.times _).neg)
    · rw [markedY_fixed_average _ _ _ _ hc hb.ne h.notMem, hu.norm, one_mul,
        sub_eq_add_neg, ← mul_neg]
      have hj := hv.remark hc hb hd ht
      rw [he] at hj
      exact (hm.product hv').add (hu.divide hj.neg)

end Machine

end Lieb.Tableau
