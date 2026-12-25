/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Counting

/-!
# Colorings of the remaining edges

Pulling a coloring back by one letter describes the next step. A strict change separates two
vertices that every earlier coloring identified.
-/

@[expose] public section

namespace LengthRows
variable {Q A E : Type}
variable {step : Q → A → Q} {c : Q → Bool} {l r : E → Q} {pick : E → A} {next : E → E}

/-- Colorings constant on the edge graph remaining at time n. -/
def Uniform (l r : E → Q) (next : E → E) (n : ℕ) (c : Q → Bool) : Prop :=
  ∀ e, Calm c l r (hop next n e)

theorem later {n j : ℕ} (h : Uniform l r next n c) (hjn : n ≤ j) :
    Uniform l r next j c := by
  induction hjn with
  | refl => exact h
  | step _ ih => exact fun e => ih (next e)

theorem pull (tr : Follows step l r pick next) (n : ℕ) :
    Uniform l r next (n + 1) c ↔
      ∀ a, Uniform l r next n (fun x => c (step x a)) := by
  constructor
  · intro h a e
    have prev := h e
    rw [hop_add] at prev
    have cur : Calm c l r (next (hop next n e)) := prev
    set f := hop next n e
    change c (step (l f) a) = c (step (r f) a)
    by_cases ha : a = pick f
    · subst a
      rcases (tr f).2.1 with ⟨u, v⟩ | ⟨u, v⟩
      · rw [u, v]
        exact cur
      · rw [u, v]
        exact Eq.symm cur
    · rw [(tr f).2.2 _ ha]
  · intro h e
    rw [hop_add]
    set f := hop next n e
    have atf : c (step (l f) (pick f)) = c (step (r f) (pick f)) := h (pick f) e
    rcases (tr f).2.1 with ⟨u, v⟩ | ⟨u, v⟩
    · rw [u, v] at atf
      exact atf
    · rw [u, v] at atf
      exact atf.symm

/-- Every coloring at the next step is already constant on the current edges. -/
def Closed (l r : E → Q) (next : E → E) (n : ℕ) : Prop :=
  ∀ c, Uniform l r next (n + 1) c → Uniform l r next n c

theorem closed_later (tr : Follows step l r pick next) {n j : ℕ}
    (h : Closed l r next n) (hjn : n ≤ j) : Closed l r next j := by
  induction hjn with
  | refl => exact h
  | @step i _ ih =>
    intro u hu
    exact (pull tr i).mpr fun a => ih _ ((pull tr (i + 1)).mp hu a)

/-- Record the uniform binary colorings marking a given state. -/
def colors (l r : E → Q) (next : E → E) (n : ℕ) (x : Q) : (Q → Bool) → Prop :=
  fun f => Uniform l r next n f ∧ f x = true

theorem colors_eq (n : ℕ) (x y : Q) :
    colors l r next n x = colors l r next n y ↔ ∀ f, Uniform l r next n f → f x = f y := by
  constructor
  · intro h f hf
    simpa [colors, hf] using congrFun h f
  · intro h
    funext f
    by_cases hf : Uniform l r next n f
    · simp [colors, hf, h f hf]
    · simp [colors, hf]

/-- Each strict change splits some component of the remaining graph, while
    the surviving edges always keep at least two vertices together. -/
theorem closed_bound [Nonempty E] [Fintype Q] (tr : Follows step l r pick next) :
    Closed l r next (Fintype.card Q - 2) := by
  have : Nonempty Q := Nonempty.map l ‹Nonempty E›
  apply stationary _ (fun n => count (colors l r next n)) (count_pos _)
    _ _ (fun _ _ a => closed_later tr a)
  · intro n
    let e := hop next n (Classical.arbitrary E)
    have h : count (colors l r next n) < count (id : Q → Q) := by
      apply count_split
      · exact fun x y eq => congrArg _ (show x = y from eq)
      · exact ⟨l e, r e, (colors_eq ..).mpr fun _ hn => hn _, (tr e).1⟩
    exact lt_of_lt_of_le h (count_le _)
  · intro n bad
    apply count_split
    · intro x y h
      exact (colors_eq ..).mpr (fun f hf =>
        (colors_eq ..).mp h f (later hf (Nat.le_succ _)))
    · unfold Closed Uniform at bad
      simp only [not_forall] at bad
      obtain ⟨f, h, e, ne⟩ := bad
      exact ⟨l (hop next n e), r (hop next n e), (colors_eq ..).mpr fun _ h0 => h0 e,
        fun eq => ne ((colors_eq ..).mp eq f h)⟩

theorem back [Nonempty E] [Fintype Q] (tr : Follows step l r pick next)
    {n j : ℕ} (hn : Fintype.card Q - 2 ≤ n) (hnj : n ≤ j)
    (h : Uniform l r next j c) : Uniform l r next n c := by
  induction hnj with
  | refl => exact h
  | @step i hi ih =>
    exact ih (closed_later tr (closed_bound tr) (hn.trans hi) c h)

end LengthRows
