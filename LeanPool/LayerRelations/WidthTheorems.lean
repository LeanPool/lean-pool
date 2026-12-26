/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Fourteen
public import LeanPool.LayerRelations.Output
public import LeanPool.LayerRelations.Sharp

/-!
# Exact-length equivalence under the edge hypotheses

The onset bound holds for arbitrary output types. The test for a returning edge map uses binary
outputs. Both examples have a zero loop at the start.
-/

@[expose] public section

namespace ExactWidth
open LengthRows
variable {Q A E C : Type}
variable {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}

/-- A common shift for all output assignments. -/
theorem uniform_shift (finiteE : Fintype E) [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (s : ℕ) :
    ∃ p : ℕ, s < p ∧ ∀ (f : Q → C) n, Fintype.card Q - 2 ≤ n →
      ∀ x y, MatchRows step f n x y ↔ MatchRows step f (n + p) x y :=
  universal_shift finiteE tr sp s

/-- Any eventual period works from |Q|-2, for arbitrary output sets. -/
theorem onset_bound (finiteE : Fintype E) [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (f : Q → C) (s d : ℕ)
    (per : ∀ j, s ≤ j → ∀ x y, MatchRows step f j x y ↔ MatchRows step f (j + d) x y)
    (n : ℕ) (hn : Fintype.card Q - 2 ≤ n) (x y : Q) :
    MatchRows step f n x y ↔ MatchRows step f (n + d) x y :=
  all_onset finiteE tr sp f s d per n hn x y

/-- Every size at least three admits a minimal accessible binary example
    attaining the edge bound, even with a zero loop at the start. -/
theorem tight (k : ℕ) :
    ∃ (t : Fin (k + 3) → Bool → Fin (k + 3)) (b : Fin (k + 3) → Bool)
      (u v : Fin (k + 2) → Fin (k + 3)) (a : Fin (k + 2) → Bool)
      (g : Fin (k + 2) → Fin (k + 2)),
      Spans u v ∧ Follows t u v a g ∧ t 0 false = 0 ∧
      (∀ x, ∃ w : List Bool, w.foldl t 0 = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ n d : ℕ, 0 < d →
        ((∀ x y, MatchRows t b n x y ↔ MatchRows t b (n + d) x y) ↔ k + 1 ≤ n) :=
  ⟨Path.step, Path.bit, Path.left, Path.right, Path.sel, Path.move, Path.spans k,
    Path.act k, rfl, Path.reach, Path.minimal, Path.exact_threshold k⟩

/-- For binary outputs and recurrent edges the periods are exactly the
    shifts preserving output agreement on each edge. -/
theorem cyclic_test (tr : Follows step l r pick next) (sp : Spans l r)
    {N : ℕ} (pos : 0 < N) (cycle : ∀ e, hop next N e = e) (o : Q → Bool) (d : ℕ) :
    Period step o d ↔ ∀ e, Calm o l r e ↔ Calm o l r (hop next d e) :=
  period_iff tr sp pos cycle o d

/-- A minimal accessible binary example with least positive eventual period 120. -/
theorem period_120 :
    ∃ (t : Fin 14 → Bool → Fin 14) (b : Fin 14 → Bool) (q : Fin 14),
      t q false = q ∧ (∀ x, ∃ w : List Bool, w.foldl t q = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ d : ℕ, Period t b d ↔ 120 ∣ d :=
  ⟨Fourteen.step, Fourteen.bit, 11, rfl,
    fun i => ⟨Fourteen.access i, Fourteen.reached i⟩,
    Fourteen.minimal, Fourteen.exact_period⟩

end ExactWidth
