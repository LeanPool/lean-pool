/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Onset
public import LeanPool.LayerRelations.PairUniform
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# A common shift for arbitrary output types

A repeated power of the edge map works for all binary tests. Projecting the output to two values
and moving into the tail transfers each eventual period.
-/

@[expose] public section

namespace LengthRows

variable {Q A E : Type}
variable {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}
variable {C : Type}

/-- Exact-length row equality for outputs in an arbitrary type. -/
def MatchRows (step : Q → A → Q) (f : Q → C) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List A, w.length = n → f (w.foldl step x) = f (w.foldl step y)

theorem project (f : Q → C) (n : ℕ) (x y : Q) :
    MatchRows step f n x y ↔ ∀ c : C → Bool, Same step (c ∘ f) n x y :=
  LayerCount.projection (step := step) (n := n) (x := x) (y := y) f

theorem repeat_hop (finiteE : Fintype E) (next : E → E) (s : ℕ) :
    ∃ j p : ℕ, s < p ∧ hop next j = hop next (j + p) := by
  classical
  let : Fintype E := finiteE
  have make (a b : ℕ) (hlt : a < b)
      (he : hop next ((s + 1) * a) = hop next ((s + 1) * b)) :
      ∃ j p : ℕ, s < p ∧ hop next j = hop next (j + p) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlt
    refine ⟨(s + 1) * a, (s + 1) * (r + 1), Nat.lt_of_succ_le
      (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ r)), ?_⟩
    rw [← Nat.mul_add, show a + (r + 1) = a + 1 + r by omega]
    exact he
  obtain ⟨a, b, ne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => hop next ((s + 1) * n))
  exact (lt_or_gt_of_ne ne).elim (fun lt => make a b lt h) (fun lt => make b a lt h.symm)

/-- One arbitrarily large shift works for every coloring, with the *same*
    starting index. This permits transferring other periods from the tail. -/
theorem universal_shift (finiteE : Fintype E) [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (s : ℕ) :
    ∃ p : ℕ, s < p ∧ ∀ (f : Q → C) n, Fintype.card Q - 2 ≤ n →
      ∀ x y, MatchRows step f n x y ↔ MatchRows step f (n + p) x y := by
  obtain ⟨j, p, hp, eq⟩ := repeat_hop finiteE next s
  have any (c : Q → Bool) : Period step c p := by
    refine ⟨j + Fintype.card Q, fun n hn =>
      same_later tr sp (stable_later (signal_stable finiteE tr) (by omega)) ?_⟩
    intro e
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
    rw [show j + r + p = j + p + r by omega, hop_add next j r, hop_add next (j + p) r, ← eq]
  refine ⟨p, hp, ?_⟩
  intro f n hn x y
  rw [project, project]
  exact forall_congr' fun c => onset finiteE tr sp (any (c ∘ f)) n hn x y

theorem all_onset (finiteE : Fintype E) [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (f : Q → C)
    (s d : ℕ) (per : ∀ j, s ≤ j → ∀ x y,
      MatchRows step f j x y ↔ MatchRows step f (j + d) x y)
    (n : ℕ) (hn : Fintype.card Q - 2 ≤ n) (x y : Q) :
    MatchRows step f n x y ↔ MatchRows step f (n + d) x y := by
  obtain ⟨p, hp, h⟩ := universal_shift (C := C) finiteE tr sp s
  rw [h f n hn x y, h f (n + d) (by omega) x y, show n + d + p = n + p + d by omega]
  exact per _ (by omega) x y

end LengthRows
