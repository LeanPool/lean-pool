/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.EdgeRows

/-!
# Returning edge maps and periods

A common return gives an edgewise criterion for binary outputs. It takes finitely many checks
when the edge family is finite. The criterion itself requires no finiteness assumption.
-/

@[expose] public section

namespace LengthRows
variable {Q A E : Type}
variable {step : Q → A → Q} {o : Q → Bool} {l r : E → Q} {pick : E → A} {next : E → E}

/-- Looking one letter further gives no new distinctions between edge words. -/
def Stable (pick : E → A) (next : E → E) (s : ℕ) : Prop :=
  ∀ e f, signal pick next s e = signal pick next s f →
    pick (hop next s e) = pick (hop next s f)

theorem hop_add (next : E → E) (n d : ℕ) (e : E) :
    hop next (n + d) e = hop next d (hop next n e) := by
  induction n generalizing e with
  | zero => simp [hop]
  | succ n ih => rw [Nat.succ_add, hop, hop, ih]

theorem sig_last (pick : E → A) (next : E → E) (n : ℕ) (e : E) :
    signal pick next (n + 1) e = signal pick next n e ++ [pick (hop next n e)] := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    change pick e :: signal pick next (n + 1) (next e) = _
    rw [ih]
    rfl

theorem growing {n : ℕ} (a : Stable pick next n) : Stable pick next (n + 1) := by
  intro e f h
  simp only [signal, List.cons.injEq] at h
  exact a _ _ h.2

theorem stable_later {s n : ℕ} (a : Stable pick next s) (h : s ≤ n) :
    Stable pick next n := by
  induction h with
  | refl => exact a
  | step _ ih => exact growing ih

theorem stable_return {d : ℕ} (hd : 0 < d) (pick : E → A)
    (cycle : ∀ e, hop next d e = e) : Stable pick next d := by
  intro e f h
  rw [cycle, cycle]
  obtain _ | n := d
  · omega
  · exact (List.cons.inj h).1

theorem stable_cmp {n : ℕ} (a : Stable pick next n) (d : ℕ) (e f : E) :
    signal pick next (n + d) e = signal pick next (n + d) f ↔
    signal pick next n e = signal pick next n f := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [Nat.add_succ, sig_last, sig_last, ← ih]
    constructor
    · intro h
      have t := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append,
        List.nil_append, List.cons.injEq] at t
      exact List.reverse_inj.mp t.2
    · intro h
      exact congrArg₂ List.append h (congrArg (fun i => [i])
        (stable_later a (Nat.le_add_right n d) e f h))

theorem same_later (tr : Follows step l r pick next) (sp : Spans l r)
    {n d : ℕ} (a : Stable pick next n)
    (calm : ∀ e, Calm o l r (hop next n e) ↔ Calm o l r (hop next (n + d) e)) (x y : Q) :
    Same step o n x y ↔ Same step o (n + d) x y := by
  rw [observed tr sp, observed tr sp]
  apply forall_congr'
  intro e
  apply span_transfer sp (fun z => eval step o z (signal pick next n e))
    (fun z => eval step o z (signal pick next (n + d) e)) _ x y
  intro f
  apply not_iff_not.mp
  rw [show (¬ eval step o (l f) (signal pick next n e) =
      eval step o (r f) (signal pick next n e)) ↔ _ from signal_test tr o f _,
    show (¬ eval step o (l f) (signal pick next (n + d) e) =
      eval step o (r f) (signal pick next (n + d) e)) ↔ _ from signal_test tr o f _]
  rw [signal_len, signal_len, stable_cmp a, ← calm]

theorem hop_mul {N : ℕ} (cycle : ∀ e, hop next N e = e) (m : ℕ) (e : E) :
    hop next (m * N) e = e := by
  induction m with
  | zero => simp [hop]
  | succ m ih => rw [Nat.succ_mul, hop_add, ih, cycle]

theorem period_iff (tr : Follows step l r pick next) (sp : Spans l r)
    {N : ℕ} (pos : 0 < N) (cycle : ∀ e, hop next N e = e) (o : Q → Bool) (d : ℕ) :
    Period step o d ↔ ∀ e, Calm o l r e ↔ Calm o l r (hop next d e) := by
  constructor
  · rintro ⟨s, h⟩ e
    have z := h (s * N) (Nat.le_mul_of_pos_right _ pos) (l e) (r e)
    rw [on_edge tr, on_edge tr, hop_add, hop_mul cycle] at z
    exact z
  · intro h
    exact ⟨N, fun n hn => same_later tr sp (stable_later (stable_return pos pick cycle) hn)
      (fun e => by rw [hop_add]; exact h _)⟩

end LengthRows
