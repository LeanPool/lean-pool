/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MachineFixed

/-! # Correctness of one step of the signed recurrence -/

public section

namespace Lieb.Tableau
namespace Machine

variable {n H t d : ℕ} {p : Nat.Partition n} {z : ℂ} {v : Table} {u : Input}
variable {cs : List (List (Fin n))} {i a b : Fin n} {xs : List (Fin n)}

private theorem drop_label (h : ((i :: (xs ++ [b])) ++ cs.flatten).Nodup) :
    ((i :: xs) ++ cs.flatten).Nodup ∧ b ∉ (i :: xs) ++ cs.flatten := by
  rw [← List.cons_append, List.append_assoc, List.singleton_append,
    List.nodup_append'] at h
  refine ⟨List.nodup_append'.mpr ⟨h.1, h.2.1.of_cons, ?_⟩, ?_⟩
  · exact fun _ ha he => h.2.2 ha (List.mem_cons_of_mem _ he)
  · rw [List.mem_append, not_or]
    exact ⟨fun e => h.2.2 e (by simp), h.2.1.notMem⟩

theorem leading_contains (hu : Admissible u p z H) (hv : Sound p z H t v)
    (h : ((i :: xs) ++ cs.flatten).Nodup) (hb : Blocks cs)
    (hd : xs.length + cs.flatten.length + d < H) (ht : xs.length + cs.flatten.length ≤ t) :
    (leading u v xs.length (lengths cs) d).Contains (leadingY p z i d xs cs) := by
  cases xs using List.reverseRecOn with
  | nil =>
    rw [leadingY_nil]
    simp only [List.length_nil, zero_add] at hd ht
    exact fixed_contains hu hv h hb hd ht
  | append_singleton ys b =>
    obtain ⟨h',hb'⟩ := drop_label h
    rw [List.length_append, List.length_singleton] at hd ht ⊢
    have hj := hv.joins h' hb (d := d) (by omega) (by omega)
    have hl := (hv i ys cs (d+1) h' hb (by omega) (by omega)).2
    cases ys using List.reverseRecOn with
    | nil =>
      rw [leadingY_insert _ _ _ _ _ _ h' hb', List.length_nil, Fintype.sum_empty, sub_zero,
        sub_eq_add_neg, ← mul_neg, ← leadingY_nil]
      exact hl.add (hu.divide hj.neg)
    | append_singleton xs a =>
      rw [List.length_append, List.length_singleton] at hd ht hl hj ⊢
      have hw := (hv i xs cs d (drop_label h').1 hb (by omega) (by omega)).1
      have hc := hv.cuts h' hb (d := d) (by omega) (by omega)
      have hw' := hw.times (xs.length + 1 + (lengths cs).sum)
      rw [leadingY_step _ _ hu.norm _ _ _ _ _ h' hb', List.length_append, List.length_cons]
      rw [lengths_sum] at hw'
      rw [leading, lengths_sum]
      convert (hl.sub hc).add (hu.divide (hw'.sub hj)) using 1
      ring

theorem Admissible.step (hu : Admissible u p z H) (hv : Sound p z H t v) :
    Sound p z H (t+1) (step u v) := by
  intro i xs cs d h hb hd ht
  have hl := leading_contains hu hv h hb hd (Nat.le_of_lt_succ ht)
  refine ⟨?_, hl⟩
  cases xs using List.reverseRecOn with
  | nil => rw [← leadingY_nil]; exact hl
  | append_singleton ys b =>
    rw [leadingY_append] at hl
    rw [List.length_append, List.length_singleton] at hd ht hl ⊢
    cases d with
    | zero =>
      rw [prevPoly, markedY_zero, sub_zero] at hl
      exact hl
    | succ d =>
      have he := (hv i ys cs d (drop_label h).1 hb (by omega) (by omega)).1
      rw [prevPoly] at hl
      have h' := hl.add he
      rw [sub_add_cancel] at h'
      exact h'

/-- Reference implementation, with fuel equal to the number of labels.
Any implementation satisfying `Sound` may be used in its place. -/
@[expose] def eval (u : Input) : ℕ → Table
  | 0 => fun _ _ _ => (Box.zero, Box.zero)
  | t+1 => sorted (step u (eval u t))

theorem Admissible.eval (hu : Admissible u p z H) (t : ℕ) : Sound p z H t (eval u t) := by
  induction t with
  | zero => intro _ _ _ _ _ _ _ ht; omega
  | succ t ih => exact (hu.step ih).sorted

end Machine

end Lieb.Tableau
